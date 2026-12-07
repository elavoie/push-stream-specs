------------------ MODULE PushStreamCrossPortRestrictions ------------------
(* Add cross-port restrictions by restricting the calling 
   and return conditions. *)

EXTENDS PushStreamInputOutputPorts2

(* Global activation across ports *)
VARIABLE activationStack

varsC == <<inputs, outputs, activeMethods, activationStack >>

CONSTANTS NULL, ACTIVEMODULE

-----------------------------------------------------------------------------
(* Helper Operators *)

activeModule == IF Len(activationStack) >= 1 THEN activationStack[1][2]
                ELSE NULL
activeMethod == IF Len(activationStack) >= 1 THEN activationStack[1][1]
                ELSE NULL
activeOutput == outputs[activeModule]
activeInput  == inputs[activeModule-1]
InputToModuleIndex(I)  == I+1
OutputToModuleIndex(I) == I
MaxModuleIndex == Len(inputs) + 1
PortActiveMethod(I) == IF Len(activeMethods[I]) >= 1 THEN activeMethods[I][1]
                       ELSE NULL
PortReturning(I) == Len(activeMethods'[I]) < Len(activeMethods[I])
                                       
-----------------------------------------------------------------------------


AbortC(I) == 
  /\ I \in 1..Len(outputs)
  /\ Abort(I) 
  /\ \/ /\ activeModule = OutputToModuleIndex(I)          (* Encapsulation *)
        /\ activeMethod = CLOSE => activeInput.closed (* Finite term. seq. *)
     \/ /\ activeModule = OutputToModuleIndex(I)+1        (* Encapsulation *)
        /\ activeMethod \in { ABORT, RESUME } =>      (* Finite term. seq. *)
           (/\ activeOutput.ended 
            /\ activeInput.closed)
  /\ activationStack' = << <<ABORT, I>> >> \o activationStack
          
AbortReturnC(I) == 
  /\ I \in 1..Len(outputs)
  /\ AbortReturn(I)
  /\ activeModule = OutputToModuleIndex(I)                (* Encapsulation *)
  /\ activeMethod = ABORT                          (* Activ. stack consist.*)
  /\ activeModule \in 2..MaxModuleIndex-1 =>    (* Restr. on Transformers. *)                                        
     LET Src == outputs[I-1]
         TIn == inputs[I-1]         (* Upstr. port terminated or yielding. *)
     IN /\ TIn.closed = Src.ended
        /\ \neg TIn.closed => TIn.paused = \neg Src.pending
  /\ activationStack' = Tail(activationStack)               
     
      
CloseC(I) == 
  /\ I \in 1..Len(inputs)
  /\ Close(I) 
  /\ \/ /\ activeModule = InputToModuleIndex(I)-1         (* Encapsulation *)
        /\ activeMethod \in { CLOSE, WRITE } =>       (* Finite term. seq. *)
           (/\ activeInput.closed
            /\ activeOutput.ended)
     \/ /\ activeModule = InputToModuleIndex(I)           (* Encapsulation *)
        /\ activeMethod = ABORT => activeOutput.ended (* Finite term. seq. *)        
  /\ activationStack' = << <<CLOSE, I+1>> >> \o activationStack       

CloseReturnC(I) == 
  /\ I \in 1..Len(inputs)
  /\ CloseReturn(I)
  /\ activeModule  = InputToModuleIndex(I)                (* Encapsulation *)
  /\ activeMethod = CLOSE                          (* Activ. stack consist.*)
  /\ activeModule \in 2..MaxModuleIndex-1 =>    (* Restr. on Transformers. *)            
     LET TOut == outputs[I+1]
         Sink == inputs[I+1]      (* Downstr. port terminated or yielding. *)
     IN /\ Sink.closed = TOut.ended
        /\ \neg Sink.closed => Sink.paused = \neg TOut.pending          
  /\ activationStack' = Tail(activationStack)
                
InputCloseC(I) ==
  /\ I \in 1..Len(inputs) 
  /\ InputClose(I)
  /\ Len(activationStack) >= 1
  /\ activeModule = InputToModuleIndex(I)                 (* Encapsulation *)
  /\ activeModule \in 2..MaxModuleIndex-1 =>    (* Restr. on Transformers. *)
     (activeMethod = ABORT => activeOutput.ended)     (* Finite term. seq. *)
  /\ UNCHANGED<<activationStack>> 
               
OutputEndC(I) == 
  /\ I \in 1..Len(outputs) 
  /\ OutputEnd(I)
  /\ activeModule = OutputToModuleIndex(I)                (* Encapsulation *)
  /\ activeModule \in 2..MaxModuleIndex-1 =>    (* Restr. on Transformers. *)
     (activeMethod = CLOSE => activeInput.closed)     (* Finite term. seq. *)
  /\ UNCHANGED<<activationStack>>

PauseC(I) ==
  /\ I \in 1..Len(inputs)  
  /\ Pause(I)
  /\ activeModule = InputToModuleIndex(I)                 (* Encapsulation *)
  /\ activeMethod = WRITE                      (* Cross-port activ. restr. *)
  /\ UNCHANGED<<activationStack>>
          
ResumeC(I) == 
  /\ I \in 1..Len(outputs) 
  /\ Resume(I)
  /\ LET M == OutputToModuleIndex(I)
     IN /\ activeModule \in M..M+1                        (* Encapsulation *)
                                               (* Cross-port activ. restr. *)
        /\ activeMethod \in { RESUME, WRITE, ACTIVEMODULE }
        /\ activationStack' = << <<RESUME, M>> >> \o activationStack
          
ResumeReturnC(I) == 
  /\ I \in 1..Len(outputs) 
  /\ ResumeReturn(I)
  /\ activeModule = OutputToModuleIndex(I)                (* Encapsulation *)
  /\ activeMethod = RESUME                         (* Activ. stack consist.*)
  /\ activeModule \in 2..MaxModuleIndex-1 =>    (* Restr. on Transformers. *)                                        
     LET Src == outputs[I-1]
         TIn == inputs[I-1]         (* Upstr. port terminated or yielding. *)
     IN /\ TIn.closed = Src.ended
        /\ \neg TIn.closed => TIn.paused = \neg Src.pending
  /\ activationStack' = Tail(activationStack)
                 
StartPendingC(I) == 
  /\ I \in 1..Len(outputs)
  /\ StartPending(I)
  /\ activeModule = OutputToModuleIndex(I)                (* Encapsulation *)
                                               (* Cross-port activ. restr. *)
  /\ activeMethod \in { RESUME, WRITE, ACTIVEMODULE } 
  /\ UNCHANGED<<activationStack>>
                 
StopPendingC(I) == 
  /\ I \in 1..Len(outputs)
  /\ StopPending(I)
  /\ activeModule = OutputToModuleIndex(I)                (* Encapsulation *)
  /\ UNCHANGED<<activationStack>>
                
UnpauseC(I) == 
  /\ I \in 1..Len(inputs)
  /\ Unpause(I)
  /\ activeModule = InputToModuleIndex(I)
                                               (* Cross-port activ. restr. *)
  /\ activeMethod \in { RESUME, ACTIVEMODULE }          
  /\ activeModule \in 2..MaxModuleIndex-1 =>    (* Restr. on Transformers. *)            
     LET TOut == outputs[I+1]
         Sink == inputs[I+1]      (* Downstr. port terminated or yielding. *)
     IN /\ Sink.closed = TOut.ended
        /\ \neg Sink.closed => Sink.paused = \neg TOut.pending                
  /\ UNCHANGED<<activationStack>>

WriteC(I) == 
    /\ I \in 1..Len(inputs)
    /\ Write(I)
    /\ activeModule = InputToModuleIndex(I)-1             (* Encapsulation *)
                                               (* Cross-port activ. restr. *)
    /\ activeMethod \in { CLOSE, RESUME, WRITE, ACTIVEMODULE }
                                              (* Cross-port activ. restr.  *)
    /\ activeMethod = WRITE => 
       outputs[I-1].pending = outputs[I].pending 
    /\ activeMethod = CLOSE => (/\ outputs[I].pending 
                                /\ inputs[I-1].closed)
    /\ activationStack' = << <<WRITE, I+1>> >> \o activationStack 
          
WriteReturnC(I) ==
  /\ I \in 1..Len(inputs) 
  /\ WriteReturn(I)
  /\ activeModule = InputToModuleIndex(I)                 (* Encapsulation *)
  /\ activeMethod = WRITE                          (* Activ. stack consist.*)    
  /\ activeModule \in 2..MaxModuleIndex-1 =>    (* Restr. on Transformers. *)            
     LET TOut == outputs[I+1]
         Sink == inputs[I+1]      (* Downstr. port terminated or yielding. *)
     IN /\ Sink.closed = TOut.ended
        /\ \neg Sink.closed => Sink.paused = \neg TOut.pending                     
  /\ activationStack' = Tail(activationStack)                
                 
StayTerminatedC == /\ StayTerminated
                   /\ UNCHANGED<<activationStack>>

-----------------------------------------------------------------------------
(* Asynchronous activation and termination *)

AsyncActivation == 
    /\ Len(activationStack) = 0 (* We may switch the active module *)
    /\ \E I \in 1..Len(inputs) :
       LET In == inputs[I]
           Out == outputs[I]
          (* Only reactivate modules with port(s) currently yielding. *)
       IN /\ \neg In.closed
          /\ \neg Out.ended
          /\ In.paused = \neg Out.pending
                (* Input reactivated *)
          /\ \/ /\ In.paused  
                /\ activationStack' = << <<ACTIVEMODULE, I+1>> >>
                (* Output reactivated *)
             \/ /\ Out.pending  
                /\ activationStack' = << <<ACTIVEMODULE, I>> >>
          /\ UNCHANGED vars

AsyncActivationReturn == 
    /\ Len(activationStack) = 1
    /\ LET M == activeModule
                        (* Producer: 1 port *)
       IN \A I \in CASE M = 1                     -> { 1 }
                        (* Consumer: 1 ports *)
                     [] M = MaxModuleIndex        -> { Len(inputs) }
                        (* Transformer: 2 ports *)
                     [] M \in 2..MaxModuleIndex-1 -> M-1..M :
           (* All module ports terminated or yielding. *)          
       LET In == inputs[I]
           Out == outputs[I]
       IN /\ In.closed = Out.ended   
          /\ \neg In.closed => In.paused = \neg Out.pending
          /\ activationStack' = Tail(activationStack)
          /\ UNCHANGED vars

-----------------------------------------------------------------------------
(* Spec with context *)

(*TypeOKC == activationStack \in Seq(1..Len(inputs)+1)*)
InitC == /\ Init
         (* activate second to last module *)
         /\ activationStack = << <<ACTIVEMODULE, Len(inputs)>> >>
    
NextC == 
  \/ \E I \in 1..Len(inputs):
      \/ AbortC(I)
      \/ AbortReturnC(I) 
      \/ CloseC(I)
      \/ CloseReturnC(I)
      \/ InputCloseC(I)
      \/ OutputEndC(I)
      \/ PauseC(I) 
      \/ ResumeC(I)
      \/ ResumeReturnC(I)
      \/ StartPendingC(I)
      \/ StopPendingC(I)
      \/ UnpauseC(I)
      \/ WriteC(I)
      \/ WriteReturnC(I)  
  \/ StayTerminatedC
  \/ AsyncActivation
  \/ AsyncActivationReturn
                  
SpecC == InitC /\ [][NextC]_varsC

FairSpecC == SpecC /\ WF_varsC(NextC)

TerminatingSpecC == FairSpecC /\ SF_varsC(\E I \in 1..Len(inputs): AbortC(I))

-----------------------------------------------------------------------------

(* Safety *)
ActivationStackConsistency ==
  [][\A I \in 1..Len(inputs) :
  (* Whenever a method is invoked on a port, this
     method and the corresponding module are also added to the
     top of the activation stack.*)
        /\ Len(activeMethods'[I]) > Len(activeMethods[I]) =>
          (/\ Len(activationStack') > Len(activationStack)
           /\ activeMethod' = PortActiveMethod(I)'
           /\ activeMethod' = ABORT  => activeModule' = OutputToModuleIndex(I)
           /\ activeMethod' = RESUME => activeModule' = OutputToModuleIndex(I)
           /\ activeMethod' = CLOSE  => activeModule' = InputToModuleIndex(I)
           /\ activeMethod' = WRITE  => activeModule' = InputToModuleIndex(I))
  (* Whenever a method returns on a port, 
     this method and the corresponding module were on the top 
     of the activation stack and are also removed from it.*)
        /\ Len(activeMethods'[I]) < Len(activeMethods[I]) =>
          (/\ Len(activationStack') < Len(activationStack)
           /\ activeMethod = PortActiveMethod(I)
           /\ activeMethod = ABORT  => activeModule = OutputToModuleIndex(I)
           /\ activeMethod = RESUME => activeModule = OutputToModuleIndex(I)
           /\ activeMethod = CLOSE  => activeModule = InputToModuleIndex(I)
           /\ activeMethod = WRITE  => activeModule = InputToModuleIndex(I))  
     ]_vars

Encapsulation ==
  [][\A I \in 1..Len(inputs) :
     LET Out == outputs[I]
         In == inputs[I]
        (* Changes on externally visible status flags are only
           made from a module own methods or an internal callback. *)
     IN /\ (Out.ended /= Out'.ended)     => activeModule = OutputToModuleIndex(I)
        /\ (Out.pending /= Out'.pending) => activeModule = OutputToModuleIndex(I)  
        /\ (In.paused /= In'.paused)     => activeModule = InputToModuleIndex(I)
        /\ (In.closed /= In'.closed)     => activeModule = InputToModuleIndex(I)
        (* Calls to protocol methods are strictly from the same module or
           the adjacent module connected to the same port. *)
        /\ Len(activeMethods'[I]) > Len(activeMethods[I]) =>  
           (/\ PortActiveMethod(I)' = ABORT  => 
                 activeModule \in OutputToModuleIndex(I)..OutputToModuleIndex(I)+1
            /\ PortActiveMethod(I)' = RESUME => 
                 activeModule \in OutputToModuleIndex(I)..OutputToModuleIndex(I)+1
            /\ PortActiveMethod(I)' = CLOSE  => 
                 activeModule \in InputToModuleIndex(I)-1..InputToModuleIndex(I)
            /\ PortActiveMethod(I)' = WRITE  => 
                 (* Write may only be triggered by previous module 
                   (cannot trigger write on oneself). *)
                 activeModule = InputToModuleIndex(I)-1)
     ]_vars

OnlyReturnWhenYieldingOrTerminatedExtended ==
  /\ OnlyReturnWhenYieldingOrTerminated   
  /\ [][
     (* Async activation return *)
     /\ \A I \in 1..Len(inputs) :
        LET Out == outputs[I]
            In  == inputs[I]
        IN (/\ PortReturning(I)
            /\ PortActiveMethod(I) \in { ACTIVEMODULE }) =>
               (* Terminated or non-terminating *)
              (/\ Out.ended = In.closed
               (* If non-terminating, yielding *)
               /\ \neg In.closed => In.paused = \neg Out.pending)
     (* Transformer cross-port restrictions *) 
     /\ \A I \in 2..Len(inputs) :
        LET Out == outputs[I]
            In == inputs[I]
            UpOut == outputs[I-1]
            UpIn == inputs[I-1]
        IN (/\ PortReturning(I) 
            /\ PortActiveMethod(I) \in { RESUME, ABORT }) => 
              (* Either terminated or non-terminating *)
             (/\ UpOut.ended = UpIn.closed
              (* When non-terminating, must be yielding *)
              /\ \neg UpIn.closed => UpIn.paused = \neg UpOut.pending)
     /\ \A I \in 1..Len(inputs)-1 :
        LET Out == outputs[I]
            In == inputs[I]
            DownOut == outputs[I+1]
            DownIn == inputs[I+1]
        IN (/\ PortReturning(I)
            /\ PortActiveMethod(I) \in { CLOSE, WRITE }) => 
              (* Either terminated or non-terminating *)
             (/\ DownOut.ended = DownIn.closed
              (* When non-terminating, must be yielding *)
              /\ \neg DownIn.closed => DownIn.paused = \neg DownOut.pending)
     ]_vars

(* Ensures finite termination sequence during 
   cross-port termination *)
TerminateOwnModuleAndPortBeforeOthers == 
  [][/\ Len(activationStack') > Len(activationStack) => 
        /\ activeMethod' = ABORT =>
            (* If aborted while closing, the input must be closed  first *) 
            /\ activeMethod = CLOSE => activeInput.closed
            (* If aborted from downstream output port,
               the module downstream must be a transformer
               and must have terminated on both sides before
               activating upstream *)
            /\ (/\ activeMethod \in { ABORT, RESUME} 
                /\ activeModule' = activeModule-1 ) => 
                    (/\ activeInput.closed 
                     /\ activeOutput.ended)
        /\ activeMethod' = CLOSE => 
            (* Idem as above, except from upstream *)
            /\ activeMethod = ABORT => activeOutput.ended
            /\ (/\ activeMethod \in { CLOSE, WRITE } 
                /\ activeModule' = activeModule+1 ) => 
                    (/\ activeInput.closed 
                     /\ activeOutput.ended)
     /\ (/\ Len(activationStack') = Len(activationStack)
         /\ activeModule = activeModule' ) =>
           (* When terminating one port of the transformer
              during the activation of the other port,
              the latter must be terminated first. *)
           /\ (/\ activeModule \in 2..MaxModuleIndex
               /\ activeMethod = ABORT
               /\ activeInput'.closed /= activeInput.closed) => 
                   activeOutput.ended 
           /\ (/\ activeModule \in 1..MaxModuleIndex-1
               /\ activeMethod = CLOSE
               /\ activeOutput'.ended /= activeOutput.ended) =>
                   activeInput.closed                      
     ]_vars
     
CrossPortActivationRestrictions ==
  [][/\ Len(activationStack') > Len(activationStack) => 
           (* Prevent triggering write during
              abort, to restrict possibilities
              during terminating. *)
        /\ activeMethod' = WRITE => 
           activeMethod \in { CLOSE, RESUME, WRITE, ACTIVEMODULE }
            (* Write may only be called when closing,
               downstream, when input is closed, and when pending *)
        /\ activeMethod' = WRITE /\ activeMethod = CLOSE =>
           (/\ activeModule' = activeModule+1  
            /\ activeOutput.pending
            /\ activeInput.closed)           
            (* Prevent triggering resume during
              abort and close, to restrict possibilities
              during terminating. *)
        /\ activeMethod' = RESUME => 
           activeMethod \in { RESUME, WRITE, ACTIVEMODULE }       
           (* Allow cross-port writing only if both are synchronously
              or asynchronously writing, otherwise
              may trigger a downstream write while both RESUME is active
              and pending is true. *)
        /\ activeMethod' = WRITE /\ activeMethod = WRITE =>
           activeOutput.pending = outputs[activeModule-1].pending
     /\ Len(activationStack') = Len(activationStack) =>
           (* Prevent pending or unpausing during
              abort or close, to restrict possibilities
              during terminating. *)
        /\ (/\ activeModule \in 1..MaxModuleIndex-1 
            /\ activeOutput'.pending = TRUE
            /\ activeOutput.pending = FALSE) => 
            activeMethod \in { RESUME, WRITE, ACTIVEMODULE } 
        /\ activeModule \in 2..MaxModuleIndex =>
            /\ (/\ activeInput'.paused = FALSE
                /\ activeInput.paused = TRUE) =>
                activeMethod \in { RESUME, ACTIVEMODULE }
           (* Prevent pausing during anything but a
              write, to simplify the protocol. *)                  
            /\ (/\ activeInput'.paused = TRUE
                /\ activeInput.paused = FALSE) => 
                activeMethod = WRITE
     ]_vars
-----------------------------------------------------------------------------
(* Liveness *)

TerminatedC == Terminated /\ activationStack = <<>>

TerminationC == <>[]TerminatedC
            
=============================================================================
\* Modification History
\* Last modified Thu Jun 11 13:21:28 CEST 2026 by lavoie
\* Created Sun May 17 09:03:45 CEST 2026 by lavoie
