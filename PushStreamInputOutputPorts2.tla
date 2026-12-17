--------------------- MODULE PushStreamInputOutputPorts2 --------------------
EXTENDS Naturals, Sequences

CONSTANT MAXPORTS, ABORT, CLOSE, RESUME, WRITE
         
VARIABLE inputs, outputs, activeMethods

vars == <<inputs, outputs, activeMethods>> 

-----------------------------------------------------------------------------
(* Helpers *)

Inputs == [
  closed: { FALSE },
  paused: BOOLEAN
]

Outputs == [
  ended: { FALSE },
  pending: { FALSE }
] 


IOPorts(N) == 
  LET RECURSIVE Helper(_, _, _)
      Helper(IS, OS, I) == 
          IF I > N THEN << { ins \in IS : \neg ins[N].paused /\ \A J \in 1..N-1 : ins[J].paused}, 
                           OS, 
                           { [ J \in 1..N |-> <<>> ] } >>
          ELSE Helper({ << t[1] >> \o t[2] : t \in Inputs \X IS },
                      { << t[1] >> \o t[2] : t \in Outputs \X OS },
                      I+1)
  
  IN Helper({<<>>}, {<<>>}, 1)
  
Max(X,Y) == IF X<Y THEN Y
            ELSE X

Min(X,Y) == IF X<Y THEN X
            ELSE Y
  

-----------------------------------------------------------------------------
(* Actions *)

Abort(I) ==
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ \neg Out.ended
       /\ \/ A = <<>>
          \/ /\ Len(A) > 0 
             /\ \/ A[1] = RESUME
                \/ In.closed /\ A[1] /= ABORT
       /\ activeMethods' = [ activeMethods EXCEPT ![I] = <<ABORT>> \o A ]
       /\ UNCHANGED<<inputs,outputs>>

AbortReturn(I) ==
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ Len(A) > 0
       /\ A[1] = ABORT
       /\ In.closed
       /\ Out.ended
       /\ \neg Out.pending
       /\ activeMethods' = [ activeMethods EXCEPT ![I] = Tail(A) ]
       /\ UNCHANGED<<inputs,outputs>>       

Close(I) ==
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ \neg In.closed
       /\ \/ A = <<>>
          \/ /\ Len(A) > 0 
             /\ \/ A[1] = WRITE
                \/ Out.ended /\ A[1] /= CLOSE
       /\ activeMethods' = [ activeMethods EXCEPT ![I] = <<CLOSE>> \o A ]
       /\ UNCHANGED<<inputs,outputs>>

CloseReturn(I) ==
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ Len(A) > 0
       /\ A[1] = CLOSE
       /\ In.closed
       /\ Out.ended
       /\ activeMethods' = [ activeMethods EXCEPT ![I] = Tail(A) ]
       /\ UNCHANGED<<inputs,outputs>>        

InputClose(I) ==
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ \neg In.closed
       /\ \/ A = <<>>            /\ \neg Out.ended
          \/ /\ Len(A) > 0
             /\ \/ A[1] = CLOSE
                \/ A[1] = WRITE  /\ \neg Out.ended
       /\ inputs' = [ inputs EXCEPT ![I].closed = TRUE ]
       /\ UNCHANGED<<outputs,activeMethods>>
   
OutputEnd(I) ==
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ \neg Out.ended
       /\ \/ A = <<>>            /\ \neg In.closed
          \/ /\ Len(A) > 0
             /\ \/ A[1] = RESUME /\ \neg In.closed
                \/ A[1] = ABORT
       /\ outputs' = [ outputs EXCEPT ![I].ended = TRUE, 
                                      ![I].pending = FALSE ]
       /\ UNCHANGED<<inputs,activeMethods>>
       
Pause(I) == 
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ \neg In.paused
       (*/\ \neg In.closed
       /\ \neg Out.ended*)
       /\ Len(A) > 0
       /\ A[1] = WRITE
       /\ inputs' = [ inputs EXCEPT ![I].paused = TRUE ]
       /\ UNCHANGED<<outputs,activeMethods>>
       
Resume(I) == 
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ \neg In.paused
       /\ \neg In.closed
       /\ \neg Out.ended
       /\ A = <<>>
       /\ \neg Out.pending
       /\ activeMethods' = [ activeMethods EXCEPT ![I] = <<RESUME>> ]
       /\ UNCHANGED<<inputs,outputs>>

ResumeReturn(I) == 
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]       
    IN /\ A = <<RESUME>>
       /\ In.closed = Out.ended
       /\ Out.ended => \neg Out.pending
       /\ \neg In.closed => (In.paused = \neg Out.pending)
       /\ activeMethods' = [ activeMethods EXCEPT ![I] = <<>> ]
       /\ UNCHANGED<<inputs,outputs>>

StartPending(I) ==  
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ \neg In.closed
       /\ \neg In.paused
       /\ \neg Out.ended
       /\ A = <<RESUME>>
       /\ \neg Out.pending
       /\ outputs' = [ outputs EXCEPT ![I].pending = TRUE ]
       /\ UNCHANGED<<inputs,activeMethods>>

StopPending(I) == 
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ In.paused
       /\ \neg In.closed
       /\ \neg Out.ended
       /\ A = <<>>
       /\ Out.pending
       /\ outputs' = [ outputs EXCEPT ![I].pending = FALSE ]
       /\ UNCHANGED<<inputs,activeMethods>>

Unpause(I) == 
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ In.paused
       /\ \neg In.closed
       /\ \neg Out.ended
       /\ A = <<>>
       /\ \neg Out.pending
       /\ inputs' = [ inputs EXCEPT ![I].paused = FALSE ]
       /\ UNCHANGED<<outputs,activeMethods>>
  
Write(I) == 
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ \neg In.paused
       /\ \neg In.closed
       /\ \neg Out.ended
       /\ \/ A = <<RESUME>> /\ \neg Out.pending
          \/ A = <<>>       /\ Out.pending
       /\ activeMethods' = [ activeMethods EXCEPT ![I] = <<WRITE>> \o A ]
       /\ UNCHANGED<<inputs,outputs>>

WriteReturn(I) ==
 /\ I \in 1..Len(inputs)
 /\ LET In==inputs[I]
        Out==outputs[I]
        A==activeMethods[I]
    IN /\ Len(A) > 0
       /\ A[1] = WRITE
       /\ In.closed = Out.ended
       /\ activeMethods' = [ activeMethods EXCEPT ![I] = Tail(A) ]
       /\ UNCHANGED<<inputs,outputs>>

-----------------------------------------------------------------------------  
(* Termination Action and Property *)    

Terminated ==
  /\ \A I \in 1..Len(inputs): 
     /\ inputs[I].closed
     /\ outputs[I].ended
     /\ activeMethods[I] = <<>>
     /\ \neg outputs[I].pending

(* Enables deadlock detection on anything but the termination states. *) 
StayTerminated ==
  /\ Terminated
  /\ UNCHANGED vars

Termination == <>[]Terminated
            
-----------------------------------------------------------------------------  
(* Spec *) 

STACKSTATES == { <<>>,
                <<RESUME>>,
                <<WRITE>>,
                <<WRITE,RESUME>>,
                <<ABORT>>,
                <<ABORT,RESUME>>,
                <<ABORT,WRITE>>,
                <<ABORT,WRITE,RESUME>>,
                <<CLOSE>>,
                <<CLOSE, RESUME>>,
                <<CLOSE, WRITE>>,
                <<CLOSE, WRITE, RESUME>>,
                <<ABORT, CLOSE>>,
                <<ABORT, CLOSE, WRITE>>,
                <<ABORT, CLOSE, WRITE, RESUME>>,
                <<CLOSE, ABORT>>,
                <<CLOSE, ABORT, RESUME>> }



TypeOK ==
 /\ Len(inputs) = Len(outputs)
 /\ Len(inputs) = Len(activeMethods) 
 /\ \A i \in 1..Len(inputs):
    /\ inputs[i]  \in [ closed: BOOLEAN, paused:  BOOLEAN ]
    /\ outputs[i] \in [ ended: BOOLEAN,  pending: BOOLEAN ]
    /\ activeMethods[i] \in STACKSTATES 
    /\ (/\ activeMethods[i] = <<WRITE>> 
        /\ \neg outputs[i].ended) => outputs[i].pending
    /\ activeMethods[i] = <<WRITE, RESUME>> => \neg outputs[i].pending
                     
Init == 
  \E n \in 1..MAXPORTS :
  LET PS == IOPorts(n)
  IN
    \E ins \in PS[1],
       outs \in PS[2],
       as \in PS[3]:       
     /\ inputs   = ins
     /\ outputs  = outs
     /\ activeMethods = as
     
Next ==
  \/ \E I \in 1..Len(inputs): 
    \/ Abort(I) 
    \/ AbortReturn(I)  
    \/ Close(I)
    \/ CloseReturn(I)
    \/ InputClose(I)
    \/ OutputEnd(I)
    \/ Pause(I) 
    \/ Resume(I)
    \/ ResumeReturn(I)
    \/ StartPending(I)
    \/ StopPending(I)
    \/ Unpause(I)
    \/ Write(I)
    \/ WriteReturn(I)  
  \/ StayTerminated  
        
Spec == Init /\ [][Next]_vars 

(* This guarantees progress of the protocol, which
   may run infinitely long. *)
FairSpec == /\ Spec 
            /\ WF_vars(Next)

(* This guarantees termination of model checking 
   without resorting to limiting the number of writes.
   Philosophically, it asserts that even an infinitely
   running stream will be aborted at some point
   in the future, e.g. to stop the computer on which
   it runs.
                                 
   We may indiscriminately ensure termination by asserting 
   Abort, Close, InputClose, or OutputEnd to be strongly fair 
   because they all are enabled infinitely often before
   termination, since the input and output alternate 
   activation. No matter the choice, the state
   space explored is the same because it is defined by 
   the safety property Spec. *)           
TerminatingSpec == FairSpec /\ SF_vars(\E I \in 1..Len(inputs): Abort(I))
            
             

-----------------------------------------------------------------------------  
(* Properties *)

(* 
   The following properties follow directly from the action definitions,
   since the corresponding state change only occurs in a single action
   and the conditions are listed as preconditions on the action. This is
   not the case for module implementations since the same state change, 
   e.g. invoking the close method, might be specified in multiple 
   actions, e.g. during the execution of RESUME or ABORT.
*)                

NoNewWriteWhilePausedOrClosed == 
(* A new write invocation on input implies it was not paused
   or closed before the invocation. *)
[][ \A I \in 1..Len(inputs) :
    LET stack  == activeMethods[I]
        method == stack[1]
        In     == inputs[I]
    IN (Len(stack') > Len(stack) /\ method'=WRITE) => 
        \neg (In.paused \/ In.closed)]_vars  

NoNewAbortWhileEnded == 
(* A new abort invocation on out implies it had not ended
   before the invocation. *)
[][ \A I \in 1..Len(inputs) :
    LET stack  == activeMethods[I]
        method == stack[1]
        Out    == outputs[I]
    IN (Len(stack') > Len(stack) /\ method'=ABORT) => 
        \neg Out.ended]_vars        

NoNewCloseWhileClosed ==
(* A new close invocation on input implies it was not closed 
   before the invocation. *)
[][ \A I \in 1..Len(inputs) :
    LET stack  == activeMethods[I]
        method == stack[1]
        In     == inputs[I]
    IN (Len(stack') > Len(stack) /\ method'=CLOSE) => 
        \neg In.closed]_vars  

NoNewResumeWhileEndedPausedorClosed ==
(* A new resume invocation on output implies it had not ended
   and the input is not paused or closed. *)
[][ \A I \in 1..Len(inputs) :
    LET stack  == activeMethods[I]
        method == stack[1]
        In     == inputs[I]
        Out    == outputs[I]
    IN (Len(stack') > Len(stack) /\ method'=RESUME) => 
        \neg In.paused /\ \neg In.closed /\ \neg Out.ended]_vars  

MonotonicTermination ==
(* Once terminated, inputs and outputs stay terminated *)
[][ \A I \in 1..Len(inputs) :
    LET In     == inputs[I]
        Out    == outputs[I]
    IN /\ (Out.ended => Out'.ended)
       /\ (In.closed => In'.closed)]_vars

TerminateActiveBeforeTerminatingOthers ==
(* When output (resp. input) is active, only call close (resp. abort)
   on port after having terminated.*)
[][ \A I \in 1..Len(inputs) :
    LET In     == inputs[I]
        Out    == outputs[I]
        stack  == activeMethods[I]
        top    == stack[1]
        prev   == stack[2]
     IN /\ (/\ Len(stack') > Len(stack)
            /\ Len(stack) >= 1
            /\ top' = CLOSE
            /\ top \in { RESUME, ABORT }) => Out.ended
        /\ (/\ Len(stack') > Len(stack)
            /\ Len(stack) >= 1
            /\ top' = ABORT
            /\ top \in { WRITE, CLOSE }) => In.closed]_vars

OnlyReturnWhenYieldingOrTerminated ==
  [][/\ \A I \in 1..Len(inputs) :
        LET Out == outputs[I]
            In == inputs[I]
        IN (/\ Len(activeMethods'[I]) < Len(activeMethods[I]) 
            /\ activeMethods[I][1] \in { RESUME, ABORT, CLOSE }) => 
              (* Either terminated or non-terminating *)
             (/\ Out.ended = In.closed
              (* When non-terminating, must be yielding *)
              /\ \neg In.closed => In.paused = \neg Out.pending)
     ]_vars

=============================================================================
\* Modification History
\* Last modified Fri May 15 10:05:19 CEST 2026 by lavoie
\* Created Thu Apr 02 10:35:23 CEST 2026 by lavoie
