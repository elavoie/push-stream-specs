--------------------- MODULE PushStreamAbstractModules ---------------------

EXTENDS Sequences, Naturals, FiniteSets

CONSTANT ABORT, CLOSE, RESUME, WRITE        
CONSTANT PRODUCER, CONSUMER, TRANSFORMER, ACTIVEMODULE
          
VARIABLES modules, stack
vars == <<modules, stack>>

Producers == [
  type: { PRODUCER },
  ended: { FALSE }, 
  pending: { FALSE }
]

Consumers == [
  type: { CONSUMER },
  closed: { FALSE },
  paused: { FALSE }
]

Transformers == [
  type: { TRANSFORMER },
  closed: { FALSE },
  ended: { FALSE },
  paused: { TRUE },
  pending: { FALSE }
]

-----------------------------------------------------------------------------
(* Helpers *)

Max(X,Y) == IF X<Y THEN Y
            ELSE X

Min(X,Y) == IF X<Y THEN X
            ELSE Y

-----------------------------------------------------------------------------
(* Consumer Actions *) 

CActivating ==
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         In == modules[i]
     IN /\ In.type = CONSUMER
        /\ method = ACTIVEMODULE
              (* InputClose *)
        /\ \/ /\ \neg In.closed   
              /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
              /\ UNCHANGED<<stack>>
              (* Abort *)
           \/ /\ \neg Out.ended
              /\ stack' = << <<ABORT, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Close *)
           \/ /\ \neg In.closed
              /\ stack' = << <<CLOSE, i>> >> \o stack
              /\ UNCHANGED<<modules>>    
              (* Unpause *)
           \/ /\ In.paused
              /\ \neg In.closed
              /\ \neg Out.ended
              /\ modules' = [ modules EXCEPT ![i].paused = FALSE ]
              /\ UNCHANGED<<stack>>
              (* Resume *)
           \/ /\ \neg In.paused
              /\ \neg In.closed
              /\ \neg Out.ended
              /\ \neg Out.pending (* Nothing pending on output checker *)
              /\ stack' = << <<RESUME, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>
              
CActivateReturn ==
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         In == modules[i]
     IN /\ In.type = CONSUMER
        /\ method = ACTIVEMODULE               
        /\ In.closed = Out.ended
        /\ \neg In.closed => In.paused = \neg Out.pending
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>  
              
CClosing ==
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         In == modules[i]
     IN /\ In.type = CONSUMER
        /\ method = CLOSE
        /\ \/ /\ \neg In.closed
              /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
              /\ UNCHANGED<<stack>>
           \/ /\ In.closed
              /\ \neg Out.ended
              /\ stack' = << <<ABORT, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>

CCloseReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         In == modules[i]
     IN /\ In.type = CONSUMER
        /\ method = CLOSE
        /\ Out.ended
        /\ In.closed
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>   


CInputClose ==
(* Identical to choice in CActivating, 
   repeated here to assert Strong Fairness *)
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == Len(modules)
         Out == modules[i-1]
         In == modules[i]
     IN /\ In.type = CONSUMER
        /\ method \in { ACTIVEMODULE, WRITE }
        /\ \neg In.closed   
        /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
        /\ UNCHANGED<<stack>>

CUnpause ==
(* Identical to choice in CActivating, 
   repeated here to assert Strong Fairness *)
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         In == modules[i]
     IN /\ In.type = CONSUMER
        /\ method = ACTIVEMODULE  
        (* Unpause *)
        /\ In.paused
        /\ \neg In.closed
        /\ \neg Out.ended
        /\ modules' = [ modules EXCEPT ![i].paused = FALSE ]
        /\ UNCHANGED<<stack>>



CWriting == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         In == modules[i]
     IN /\ In.type = CONSUMER
        /\ method = WRITE
              (* Pause *)
        /\ \/ /\ \neg In.paused
              /\ modules' = [ modules EXCEPT ![i].paused = TRUE ]
              /\ UNCHANGED<<stack>>
              (* InputClosed *)
           \/ /\ \neg In.closed
              /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
              /\ UNCHANGED<<stack>>
              (* Close *)
           \/ /\ \neg In.closed
              /\ stack' = << <<CLOSE, i>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Abort Output *)
           \/ /\ In.closed
              /\ \neg Out.ended
              /\ stack' = << <<ABORT, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>
              
CWriteReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         In == modules[i]
     IN /\ In.type = CONSUMER
        /\ method = WRITE
        /\ \/ /\ \neg In.closed
              /\ \neg Out.ended
           \/ /\ In.closed
              /\ Out.ended
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>

-----------------------------------------------------------------------------
(* Producer Actions *) 

PActivating ==
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i]
         In == modules[i+1]
     IN /\ Out.type = PRODUCER
        /\ method = ACTIVEMODULE
              (* OutputEnd *)
        /\ \/ /\ \neg Out.ended   
              /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                             ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>>
              (* Abort *)
           \/ /\ \neg Out.ended
              /\ stack' = << <<ABORT, i>> >> \o stack
              /\ UNCHANGED<<modules>>   
              (* Close *)
           \/ /\ \neg In.closed
              /\ stack' = << <<CLOSE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Resume *)
           \/ /\ \neg Out.ended
              /\ \neg Out.pending
              /\ \neg In.paused
              /\ \neg In.closed
              /\ stack' = << <<RESUME, i>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Stop Pending **)
           \/ /\ \neg Out.ended
              /\ In.paused
              /\ Out.pending
              /\ modules' = [ modules EXCEPT ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>>
              (* Async Write *)
           \/ /\ \neg Out.ended
              /\ Out.pending
              /\ \neg In.paused
              /\ \neg In.closed
              /\ stack' = << <<WRITE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>  
                          

PActivateReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i]
         In == modules[i+1]
     IN /\ Out.type = PRODUCER
        /\ method = ACTIVEMODULE                
        /\ \/ /\ In.closed
              /\ Out.ended
           \/ /\ \neg In.closed
              /\ \neg Out.ended
              /\ In.paused = \neg Out.pending
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>  

     
PAborting ==  
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i]
         In == modules[i+1]
     IN /\ Out.type = PRODUCER
        /\ method = ABORT
        /\ \/ /\ \neg Out.ended
              /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                             ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>>
           \/ /\ Out.ended
              /\ \neg In.closed
              /\ stack' = << <<CLOSE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>

PAbortReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i]
         In == modules[i+1]
     IN /\ Out.type = PRODUCER
        /\ method = ABORT
        /\ Out.ended
        /\ \neg Out.pending
        /\ In.closed
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>   

PAsyncWrite ==
(* Identical to choice in PActivating, 
   repeated here to assert Strong Fairness *)
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i]
         In == modules[i+1]
     IN /\ Out.type = PRODUCER
        /\ method = ACTIVEMODULE
           (* Async Write *)
        /\ \neg Out.ended
        /\ Out.pending
        /\ \neg In.paused
        /\ \neg In.closed
        /\ stack' = << <<WRITE, i+1>> >> \o stack
        /\ UNCHANGED<<modules>>  

POutputEnd ==
(* Identical to choice in PActivating, 
   repeated here to assert Strong Fairness *)
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i]
         In == modules[i+1]
     IN /\ Out.type = PRODUCER
        /\ method \in { ACTIVEMODULE, RESUME } 
        /\ \neg Out.ended
        /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                       ![i].pending = FALSE ]
        /\ UNCHANGED<<stack>>  

PResuming ==
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i]
         In == modules[i+1]
     IN /\ Out.type = PRODUCER
        /\ method=RESUME
              (* OutputEnd *)
        /\ \/ /\ \neg Out.ended
              /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                             ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>> 
              (* Abort *)
           \/ /\ \neg Out.ended
              /\ stack' = << <<ABORT, i>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Close *)
           \/ /\ Out.ended
              /\ \neg In.closed
              /\ stack' = << <<CLOSE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Start Pending **)
           \/ /\ \neg Out.ended
              /\ \neg In.paused
              /\ \neg In.closed
              /\ \neg Out.pending
              /\ modules' = [ modules EXCEPT ![i].pending = TRUE ]
              /\ UNCHANGED<<stack>>
              (* Sync Write *)
           \/ /\ \neg Out.ended
              /\ \neg Out.pending
              /\ \neg In.paused
              /\ \neg In.closed
              /\ stack' = << <<WRITE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>   

PResumeReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i]
         In == modules[i+1]
     IN /\ Out.type = PRODUCER
        /\ method=RESUME
        /\ Out.ended = In.closed
        /\ \/ \neg Out.ended /\ In.paused 
           \/ Out.ended      /\ In.closed
           \/ Out.pending    /\ \neg Out.ended
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>
        
-----------------------------------------------------------------------------
(* Transformer Actions *) 

TActivating ==
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method = ACTIVEMODULE
        
        /\ (* Downstream Port *)
              (* OutputEnd *)
           \/ /\ \neg T.ended   
              /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                             ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>>
              (* Abort *)
           \/ /\ \neg T.ended
              /\ stack' = << <<ABORT, i>> >> \o stack
              /\ UNCHANGED<<modules>>   
              (* Close *)
           \/ /\ \neg In.closed
              /\ stack' = << <<CLOSE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>     
              (* Stop Pending *)
           \/ /\ \neg T.ended
              /\ In.paused
              /\ T.pending
              /\ modules' = [ modules EXCEPT ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>> 
              (* Async Write *)
           \/ /\ \neg T.ended
              /\ T.pending
              /\ \neg In.paused
              /\ \neg In.closed
              /\ stack' = << <<WRITE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>  
              
           (* Upstream Port *)               
              (* InputClose *)
           \/ /\ \neg T.closed   
              /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
              /\ UNCHANGED<<stack>>
              (* Abort *)
           \/ /\ \neg Out.ended
              /\ stack' = << <<ABORT, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Close *)
           \/ /\ \neg T.closed
              /\ stack' = << <<CLOSE, i>> >> \o stack
              /\ UNCHANGED<<modules>>    
              (* Unpause *)
           \/ /\ T.paused
              /\ \neg T.closed
              /\ \neg Out.ended
              (* Only unpause if downstream port has been resumed *)
              /\ \neg T.ended /\ \neg In.closed => In.paused = \neg T.pending
              /\ modules' = [ modules EXCEPT ![i].paused = FALSE ]
              /\ UNCHANGED<<stack>>
              (* Resume self *)
           \/ /\ \neg T.ended
              /\ \neg T.pending
              /\ \neg In.closed
              /\ \neg In.paused 
              /\ stack' = << <<RESUME, i>> >> \o stack
              /\ UNCHANGED<<modules>> 
              (* Resume upstream *)
           \/ /\ \neg Out.ended
              /\ \neg Out.pending
              /\ \neg T.closed
              /\ \neg T.paused 
              /\ stack' = << <<RESUME, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>               
 
TActivateReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method = ACTIVEMODULE                
        /\ T.closed = Out.ended
        /\ \neg T.closed => T.paused = \neg Out.pending
        /\ T.ended = In.closed
        /\ \neg In.closed => In.paused = \neg T.pending
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>  

TAborting ==  
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Src  == modules[i-1]
         T    == modules[i]
         Sink == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method = ABORT
           (* Downstream Port: We must terminate the port. *)  
        /\ \/ /\ \neg T.ended
              /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                             ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>>
           \/ /\ T.ended
              /\ \neg Sink.closed
              /\ stack' = << <<CLOSE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>
              
           (* Upstream Port: T may terminate the port
              but is not obliged to. T should not reactivate
              the output from an abort: either T is paused
              and it or another paused module downstream will
              reactivate later, or Out is pending and does not
              need reactivation.
               *)               
              (* InputClose *)
           \/ /\ T.ended
              /\ \neg T.closed   
              /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
              /\ UNCHANGED<<stack>>
              (* Abort *)
           \/ /\ T.ended
              /\ T.closed
              /\ \neg Src.ended
              /\ stack' = << <<ABORT, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Close *)
           \/ /\ T.ended
              /\ \neg T.closed
              /\ stack' = << <<CLOSE, i>> >> \o stack
              /\ UNCHANGED<<modules>>
            

TAbortReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Src  == modules[i-1]
         T    == modules[i]
         Sink == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method = ABORT
        /\ T.ended
        /\ \neg T.pending
        /\ Sink.closed
        /\ T.closed = Src.ended
        /\ \neg T.closed => T.paused = \neg Src.pending
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>   

              
TClosing ==
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method = CLOSE
           (* Upstream port: we must terminate *)
        /\ \/ /\ \neg T.closed
              /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
              /\ UNCHANGED<<stack>>
           \/ /\ T.closed
              /\ \neg Out.ended
              /\ stack' = << <<ABORT, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>
              
           (* Downstream port : we may terminate. Except for a write,
              we do not need to consider activation cases 
              for the same reasons as for TAborting's upstream case. *)           
              (* OutputEnd *)
           \/ /\ \neg T.ended   
              /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                             ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>>
              (* Abort *)
           \/ /\ \neg T.ended
              /\ T.closed
              /\ stack' = << <<ABORT, i>> >> \o stack
              /\ UNCHANGED<<modules>>   
              (* Close *)
           \/ /\ T.closed
              /\ T.ended
              /\ \neg In.closed 
              /\ stack' = << <<CLOSE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>            
              (* Stop Pending *)
           \/ /\ \neg T.ended
              /\ In.paused
              /\ T.pending
              /\ modules' = [ modules EXCEPT ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>>  
              (* Write *)
           \/ /\ T.closed
              /\ T.pending
              /\ \neg T.ended
              /\ \neg In.closed 
              /\ \neg In.paused
              (* We may only write during close if resume has previously returned.
                 In a concrete module, this is ensured by not writing unless
                 we have been written to before. *)
              /\ \A j \in 1..Len(stack): stack[j][1] /= RESUME \/ stack[j][2] /= i
              /\ stack' = << <<WRITE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>                   
             
TCloseReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method = CLOSE
        /\ Out.ended
        /\ T.closed
        /\ T.ended = In.closed
        /\ \neg T.ended /\ T.pending => \neg In.paused
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>  


TInputClose ==
(* Identical to choice in TActivating, 
   repeated here to assert Strong Fairness *)
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method \in { ACTIVEMODULE, WRITE }
        /\ \neg T.closed   
        /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
        /\ UNCHANGED<<stack>>

TOutputEnd ==
(* Identical to choice in TActivating, 
   repeated here to assert Strong Fairness *)
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method \in { ACTIVEMODULE, RESUME  } 
        /\ \neg T.ended
        /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                       ![i].pending = FALSE ]
        /\ UNCHANGED<<stack>> 

TResuming ==
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method=RESUME
        
           (* Downstream port *)
              (* OutputEnd *)
        /\ \/ /\ \neg T.ended
              /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                             ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>> 
              (* Abort *)
           \/ /\ \neg T.ended
              /\ stack' = << <<ABORT, i>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Close *)
           \/ /\ T.ended
              /\ \neg In.closed
              /\ stack' = << <<CLOSE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Start Pending **)
           \/ /\ \neg T.ended
              /\ \neg In.paused
              /\ \neg In.closed
              /\ \neg T.pending
              /\ modules' = [ modules EXCEPT ![i].pending = TRUE ]
              /\ UNCHANGED<<stack>>
              (* Sync Write *)
           \/ /\ \neg T.ended
              /\ \neg T.pending
              /\ \neg In.paused
              /\ \neg In.closed
              /\ stack' = << <<WRITE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>   

           (* Upstream Port *)               
              (* InputClose *)
           \/ /\ \neg T.closed   
              /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
              /\ UNCHANGED<<stack>>
              (* Abort *)
           \/ /\ T.closed
              /\ \neg Out.ended
              /\ stack' = << <<ABORT, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Close *)
           \/ /\ \neg T.closed
              /\ stack' = << <<CLOSE, i>> >> \o stack
              /\ UNCHANGED<<modules>>    
              (* Unpause *)
           \/ /\ T.paused
              /\ \neg T.closed
              /\ \neg Out.ended
              /\ modules' = [ modules EXCEPT ![i].paused = FALSE ]
              /\ UNCHANGED<<stack>>
              (* Resume *)
           \/ /\ \neg T.paused
              /\ \neg T.closed
              /\ \neg Out.ended
              /\ \neg Out.pending 
              /\ stack' = << <<RESUME, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>               

TResumeReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method=RESUME
        
        (* Downstream port *)
        /\ T.ended = In.closed
        /\ \/ \neg T.ended /\ In.paused
           \/ T.ended      /\ In.closed
           \/ T.pending    /\ \neg T.ended 
           
        (* Upstream port *)  
        /\ T.closed = Out.ended
        /\ \neg T.closed => T.paused = \neg Out.pending
               
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>

TUnpause ==
(* Identical to choice in TActivating, 
   repeated here to assert Strong Fairness *)
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method \in { ACTIVEMODULE }
        /\ T.paused
        /\ \neg T.closed
        /\ \neg Out.ended
        /\ modules' = [ modules EXCEPT ![i].paused = FALSE ]
        /\ UNCHANGED<<stack>>

TWriting == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method = WRITE
        
           (* Upstream port *)
              (* Pause *)
        /\ \/ /\ \neg T.paused
              /\ modules' = [ modules EXCEPT ![i].paused = TRUE ]
              /\ UNCHANGED<<stack>>
              (* InputClosed *)
           \/ /\ \neg T.closed
              /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
              /\ UNCHANGED<<stack>>
              (* Close *)
           \/ /\ \neg T.closed
              /\ stack' = << <<CLOSE, i>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Abort Output *)
           \/ /\ T.closed
              /\ \neg Out.ended
              /\ stack' = << <<ABORT, i-1>> >> \o stack
              /\ UNCHANGED<<modules>>

           (* Downstream Port *)
              (* OutputEnd *)
           \/ /\ \neg T.ended   
              /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                             ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>>
              (* Abort *)
           \/ /\ \neg T.ended
              /\ stack' = << <<ABORT, i>> >> \o stack
              /\ UNCHANGED<<modules>>   
              (* Close *)
           \/ /\ T.ended
              /\ \neg In.closed
              /\ stack' = << <<CLOSE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>
              (* Start Pending **)
           \/ /\ \neg T.ended
              /\ \neg In.paused
              /\ \neg In.closed
              /\ \neg T.pending
              /\ modules' = [ modules EXCEPT ![i].pending = TRUE ]
              /\ UNCHANGED<<stack>>             
              (* Stop Pending *)
           \/ /\ \neg T.ended
              /\ In.paused
              /\ T.pending
              /\ modules' = [ modules EXCEPT ![i].pending = FALSE ]
              /\ UNCHANGED<<stack>>            
              (* Write *)
           \/ /\ \neg T.ended
              /\ \neg In.paused
              /\ \neg In.closed
              /\ Out.pending = T.pending
              /\ stack' = << <<WRITE, i+1>> >> \o stack
              /\ UNCHANGED<<modules>>  
              
TWriteReturn == 
  /\ Len(stack) > 0
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         Out == modules[i-1]
         T   == modules[i]
         In  == modules[i+1]
     IN /\ T.type = TRANSFORMER
        /\ method = WRITE
        /\ T.closed = Out.ended
        /\ T.ended = In.closed
        /\ \neg T.ended /\ Out.pending => 
           In.paused = \neg T.pending
        /\ \neg In.paused \/ \neg T.pending
        /\ stack' = Tail(stack)
        /\ UNCHANGED<<modules>>
 

                
-----------------------------------------------------------------------------
(* Predicates *)

ModuleTerminated(i) ==
  CASE i=1            -> modules[i].ended /\ \neg modules[i].pending
    [] i=Len(modules) -> modules[i].closed
    [] OTHER          -> /\ modules[i].ended 
                         /\ \neg modules[i].pending
                         /\ modules[i].closed

Terminated == 
    /\ stack = <<>>
    /\ \A i \in 1..Len(modules) : ModuleTerminated(i) 
    
-----------------------------------------------------------------------------
(* Common Actions *) 

Activate ==
  /\ Len(stack) = 0
  /\ \/ \E j \in 1..Len(modules)-1: 
         /\ \neg modules[j].ended
         /\ modules[j].pending
         /\ modules[j].type \in { PRODUCER, TRANSFORMER }
         /\ stack' = << <<ACTIVEMODULE, j>> >> \o stack
     \/ \E j \in 2..Len(modules):
         /\ \neg modules[j].closed
         /\ modules[j].paused 
         /\ modules[j].type \in { TRANSFORMER, CONSUMER }
         /\ stack' = << <<ACTIVEMODULE, j>> >> \o stack 
  /\ UNCHANGED<<modules>>               

StayTerminated ==
  /\ Terminated
  /\ UNCHANGED<<modules,stack>>
             
-----------------------------------------------------------------------------
(* Liveness *)

Termination == <>[]Terminated

-----------------------------------------------------------------------------

TypeOK == TRUE

Init == 
  /\ \/ \E P \in Producers, C \in Consumers:
         modules = <<P, C>>
     \/ \E P \in Producers, T \in Transformers, C \in Consumers:
         modules = <<P, T, C>>           
     \/ \E P \in Producers, T1 \in Transformers, T2 \in Transformers, C \in Consumers:
         modules = <<P, T1, T2, C>> 
  /\ stack = << <<ACTIVEMODULE, Len(modules)-1>> >>

Next == 

  \/ CActivating
  \/ CActivateReturn
  \/ CClosing
  \/ CCloseReturn
  \/ CWriting
  \/ CWriteReturn
  
  \/ PActivating
  \/ PActivateReturn
  \/ PAborting
  \/ PAbortReturn
  \/ PResuming
  \/ PResumeReturn

  \/ TActivating
  \/ TActivateReturn
  \/ TAborting
  \/ TAbortReturn
  \/ TClosing
  \/ TCloseReturn
  \/ TResuming
  \/ TResumeReturn
  \/ TWriting
  \/ TWriteReturn
  
  \/ Activate
  \/ StayTerminated 
  
  
Spec == Init /\ [][Next]_vars 

FairSpec ==
  /\ Spec
  /\ WF_vars(Next)
  /\ SF_vars(PAsyncWrite)
  /\ SF_vars(CUnpause)
  /\ SF_vars(TUnpause)
  
TerminatingSpec == 
  /\ FairSpec 
  /\ SF_vars(POutputEnd)
  /\ SF_vars(CInputClose)
  /\ SF_vars(TInputClose)
  /\ SF_vars(TOutputEnd)  

=============================================================================
\* Modification History
\* Last modified Thu Jun 11 13:21:02 CEST 2026 by lavoie
\* Created Tue May 19 08:20:16 CEST 2026 by lavoie
