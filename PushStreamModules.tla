------------------------- MODULE PushStreamModules -------------------------

EXTENDS Sequences, Naturals, FiniteSets

CONSTANTS CLOSE, DONE, WRITE, CALLBACK, RESUME, ENDED, ABORT, WRITING, ENDING,
          WRITTEN, MAXPORTS, ACTIVEMODULE, VALUES
          
VARIABLES modules, stack, pcstack

vars == <<modules, stack, pcstack>>

stacks == <<stack, pcstack>>


Max(x,y) == IF x >= y THEN x ELSE y
Min(x,y) == IF x <= y THEN x ELSE y


InvokeMethod(T,I) ==
    /\ stack' = << <<T, I>> >> \o stack
    /\ pcstack' = << 0 >> \o pcstack

ReturnFromMethod == 
    /\ stack' = Tail(stack)
    /\ pcstack' = Tail(pcstack)

-----------------------------------------------------------------------------
(* Producer: Empty *)

CONSTANTS MEMPTY

EmptyInit == [
  type     |-> MEMPTY,
  ended    |-> FALSE,
  pending  |-> FALSE
]

EmptyT == [
  type:  {MEMPTY},
  ended: BOOLEAN,
  pending: BOOLEAN 
]

EmptyAborting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MEMPTY
      /\ Len(stack)>0  
      /\ stack[1][1]=ABORT
      /\ stack[1][2]=i
      /\ \/ /\ pcstack[1] = 0
            /\ modules' = [ modules EXCEPT ![i].ended = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pcstack[1] = 1
            /\ IF \neg sink.closed THEN
                  /\ stack' = << <<CLOSE, i+1 >> >> \o stack
                  /\ pcstack' = <<0>>               \o [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules>>
               ELSE
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules, stack>>
   
EmptyAbortReturn ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MEMPTY
      /\ m.ended
      /\ sink.closed
      /\ Len(stack)>0  
      /\ stack[1][1]=ABORT
      /\ stack[1][2]=i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>    

EmptyActivating == 
  (* Not written in a sequential style because
     this captures what external events may happen
     at the interface of this module *)
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       frame == stack[1]
       method == frame[1]
       j == frame[2]
   IN /\ m.type = MEMPTY
      /\ Len(stack)=1
      /\ i = j
      /\ method = ACTIVEMODULE
      /\ \/ /\ \neg m.ended
            /\ InvokeMethod(ABORT, i)
         \/ /\ \neg m.ended
            /\ \neg m.pending
            /\ \neg sink.paused
            /\ \neg sink.closed
            /\ InvokeMethod(RESUME, i)
      /\ UNCHANGED<<modules>>

EmptyResuming == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MEMPTY
      /\ Len(stack)>0  
      /\ stack[1][1]=RESUME
      /\ stack[1][2]=i
      /\ \/ /\ pcstack[1] = 0
            /\ modules' = [ modules EXCEPT ![i].ended = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED stack
         \/ /\ pcstack[1] = 1
            /\ IF \neg sink.closed THEN
                  /\ stack' = << <<CLOSE, i+1>> >> \o stack
                  /\ pcstack' = << 0 >> \o [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules>>
               ELSE 
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules, stack>>

EmptyResumeReturn ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MEMPTY
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>
      
Empty == 
  \/ EmptyActivating
  \/ EmptyAborting
  \/ EmptyAbortReturn
  \/ EmptyResuming
  \/ EmptyResumeReturn        

-----------------------------------------------------------------------------
(* Producer: Count *)

CONSTANTS MCOUNT

CountInit(N) == [
  type     |-> MCOUNT,
  ended    |-> FALSE,
  pending  |-> FALSE,
  i        |-> 0,
  max      |-> N
]

CountT == [ 
  type: { MCOUNT },
  ended: BOOLEAN,
  pending: { FALSE },
  i: Nat,
  max: Nat
]

CountAborting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MCOUNT
      /\ Len(stack)>0  
      /\ stack[1][1]=ABORT
      /\ stack[1][2]=i
      /\ \/ /\ pcstack[1] = 0
            /\ modules' = [ modules EXCEPT ![i].ended = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pcstack[1] = 1
            /\ IF \neg sink.closed THEN
                  /\ stack' = << <<CLOSE, i+1 >> >> \o stack
                  /\ pcstack' = <<0>>               \o [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules>>
               ELSE
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules, stack>> 
 
CountAbortReturn ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MCOUNT
      /\ m.ended
      /\ sink.closed
      /\ Len(stack)>0  
      /\ stack[1][1]=ABORT
      /\ stack[1][2]=i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

CountActivating ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       frame == stack[1]
       method == frame[1]
       j == frame[2]
   IN /\ m.type = MCOUNT
      /\ Len(stack)=1
      /\ i = j
      /\ method = ACTIVEMODULE
      /\ \/ /\ \neg m.ended
            /\ InvokeMethod(ABORT, i)
         \/ /\ \neg m.ended
            /\ \neg m.pending
            /\ \neg sink.paused
            /\ \neg sink.closed
            /\ InvokeMethod(RESUME, i)
      /\ UNCHANGED<<modules>>


CountResuming == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MCOUNT
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ pcstack[1] /= DONE
      /\ \/ /\ pcstack[1] = 0
            /\ IF m.i > m.max THEN
                 /\ modules' = [ modules EXCEPT ![i].ended = TRUE ]
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
                 /\ UNCHANGED stack
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
                 /\ UNCHANGED<<modules, stack>>
         \/ /\ pcstack[1] = 1
               (* While loop *)
            /\ IF m.i <= m.max /\ \neg sink.closed /\ \neg sink.paused THEN 
                 /\ modules' = [ modules EXCEPT ![i].i = m.i+1 ]
                 /\ InvokeMethod(WRITE, i+1)
               ELSE
                 /\ modules' = [ modules EXCEPT ![i].ended = m.ended \/ m.i > m.max ]
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<stack>>
         \/ /\ pcstack[1] = 2
            /\ IF m.ended /\ \neg sink.closed THEN
                   /\ pcstack' = << 0 >> \o [ pcstack EXCEPT ![1] = DONE ]
                   /\ stack'   = << <<CLOSE, i+1>> >> \o stack
               ELSE
                   /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                   /\ UNCHANGED <<stack>>
            /\ UNCHANGED<<modules>>
         


CountResumeReturn ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MCOUNT
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ pcstack[1]  = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>
      
Count == 
  \/ CountAborting
  \/ CountAbortReturn
  \/ CountActivating
  \/ CountResuming
  \/ CountResumeReturn

-----------------------------------------------------------------------------
(* Producer: Count Infinite *)

CONSTANTS MCOUNTINF

(* Similar to Count but does not track how many writes have been done,
   nor any upper bound. It uses only a subset of actions of count and
   can still be verified for conformity with the push-stream protocol
   because the state space to verify is finite. This would not be the
   case if the module state counted the number of writes that 
   have been done so far, since the state space would then be infinite. *)

CountInfInit == [
  type     |-> MCOUNTINF,
  ended    |-> FALSE,
  pending  |-> FALSE
]

CountInfT == [ 
  type: { MCOUNTINF },
  ended: BOOLEAN,
  pending: { FALSE }
]

CountInfAborting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MCOUNTINF
      /\ Len(stack)>0  
      /\ stack[1][1]=ABORT
      /\ stack[1][2]=i
      /\ \/ /\ pcstack[1] = 0
            /\ modules' = [ modules EXCEPT ![i].ended = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pcstack[1] = 1
            /\ IF \neg sink.closed THEN
                  /\ stack' = << <<CLOSE, i+1 >> >> \o stack
                  /\ pcstack' = <<0>>               \o [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules>>
               ELSE
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules, stack>> 
 
CountInfAbortReturn ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MCOUNTINF
      /\ m.ended
      /\ sink.closed
      /\ Len(stack)>0  
      /\ stack[1][1]=ABORT
      /\ stack[1][2]=i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

CountInfActivating ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       frame == stack[1]
       method == frame[1]
       j == frame[2]
   IN /\ m.type = MCOUNTINF
      /\ Len(stack)=1
      /\ i = j
      /\ method = ACTIVEMODULE
      /\ \/ /\ \neg m.ended
            /\ InvokeMethod(ABORT, i)
         \/ /\ \neg m.ended
            /\ \neg m.pending
            /\ \neg sink.paused
            /\ \neg sink.closed
            /\ InvokeMethod(RESUME, i)
      /\ UNCHANGED<<modules>>


CountInfResuming == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MCOUNTINF
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ pcstack[1] /= DONE
      /\ \/ /\ pcstack[1] = 0
               (* While loop *)
            /\ IF \neg m.ended /\ \neg sink.closed /\ \neg sink.paused THEN 
                 /\ InvokeMethod(WRITE, i+1)
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>>      
         \/ /\ pcstack[1] = 2
            /\ IF m.ended /\ \neg sink.closed THEN
                   /\ pcstack' = << 0 >> \o [ pcstack EXCEPT ![1] = DONE ]
                   /\ stack'   = << <<CLOSE, i+1>> >> \o stack
               ELSE
                   /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                   /\ UNCHANGED <<stack>>
            /\ UNCHANGED<<modules>>
         


CountInfResumeReturn ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MCOUNTINF
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ pcstack[1]  = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>
      
CountInf == 
  \/ CountInfAborting
  \/ CountInfAbortReturn
  \/ CountInfActivating
  \/ CountInfResuming
  \/ CountInfResumeReturn

-----------------------------------------------------------------------------
(* Transformer: Generic *)
  
TransformerAborting(T) == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       source == modules[i-1]
   IN /\ m.type = T
      /\ Len(stack)>0  
      /\ stack[1][1] = ABORT
      /\ stack[1][2] = i
      /\ \/ /\ pcstack[1] = 0
            /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                           ![i].pending = FALSE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED stack 
         \/ /\ pcstack[1] = 1
            /\ IF \neg sink.closed THEN
                 /\ stack' = << <<CLOSE, i+1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules>>
               ELSE 
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules,stack>>
         \/ /\ pcstack[1] = 2
            /\ IF \neg m.closed THEN
                 /\ stack' = << <<CLOSE, i>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 3 ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
                 /\ UNCHANGED<<modules,stack>>   
         \/ /\ pcstack[1] = 3
            /\ IF \neg source.ended THEN
                 /\ stack' = << <<ABORT, i-1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules,stack>>
   
TransformerAbortReturn(T) ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       source == modules[i-1]
   IN /\ m.type = T
      /\ m.ended
      /\ m.closed
      /\ sink.closed
      /\ source.ended
      /\ Len(stack)>0  
      /\ stack[1][1] = ABORT
      /\ stack[1][2] = i
      /\ pcstack[1]  = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

TransformerActivating ==
  \E i \in 2..Len(modules)-1 :
   LET m == modules[i]
       sink == modules[i+1]
       frame == stack[1]
       method == frame[1]
       j == frame[2]
   IN /\ Len(stack)=1
      /\ i = j
      /\ method = ACTIVEMODULE
      /\ \/ /\ \neg m.ended
            /\ InvokeMethod(ABORT, i)
         \/ /\ \neg m.closed
            /\ InvokeMethod(CLOSE, i)
         \/ /\ \neg m.ended
            /\ \neg m.pending
            /\ \neg sink.paused
            /\ \neg sink.closed
            /\ InvokeMethod(RESUME, i)
      /\ UNCHANGED<<modules>>

TransformerClosing(T) ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       source == modules[i-1]
   IN /\ m.type = T
      /\ Len(stack)>0  
      /\ stack[1][1] = CLOSE
      /\ stack[1][2] = i          
      /\ \/ /\ pcstack[1] = 0
            /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED stack 
         \/ /\ pcstack[1] = 1
            /\ IF \neg source.ended THEN
                 /\ stack' = << <<ABORT, i-1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules>>
               ELSE 
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules,stack>>
         \/ /\ pcstack[1] = 2
            /\ IF \neg m.ended THEN
                 /\ stack' = << <<ABORT, i>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 3 ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
                 /\ UNCHANGED<<modules,stack>>   
         \/ /\ pcstack[1] = 3
            /\ IF \neg sink.closed THEN
                 /\ stack' = << <<CLOSE, i+1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules,stack>>

TransformerCloseReturn(T) == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
   IN /\ m.type = T
      /\ m.closed
      /\ m.ended
      /\ source.ended
      /\ sink.closed
      /\ Len(stack)>0  
      /\ stack[1][1] = CLOSE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE      
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

TransformerResuming(T) == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
   IN /\ m.type = T
      /\ Len(stack)>0  
      /\ stack[1][1]=RESUME
      /\ stack[1][2]=i
      /\ \/ /\ pcstack[1] = 0
            /\ \neg sink.paused     (* Redundant, follow from protocol and transformer close and abort impl. *)
            /\ \neg m.closed 
            /\ \neg m.ended
            /\ \neg source.ended
            /\ \neg source.pending 
            /\ modules' = [ modules EXCEPT ![i].paused = FALSE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pcstack[1] = 1
            /\ stack' = << <<RESUME, i-1>> >> \o stack
            /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
            /\ UNCHANGED<<modules>>
         \/ /\ pcstack[1] = 2
            /\ modules' = [ modules EXCEPT ![i].pending = source.pending ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<stack>>

TransformerResumeReturn(T) == 
  \E i \in 1..Len(modules) :
   LET source == modules[i-1]
       m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = T
      /\ source.ended = m.closed
      /\ \neg m.closed => m.paused = \neg source.pending
      /\ m.ended = sink.closed
      /\ \neg m.ended => sink.paused = \neg m.pending
      /\ m.closed = m.ended
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>  

-----------------------------------------------------------------------------
(* Transformer: AsyncMap *)

CONSTANTS MASYNCMAP

(* We do not model the result of the function that we use for mapping,
   we are only interested in the synchronization behaviour. *)
AsyncMapInit == [
  type     |-> MASYNCMAP,
  closed   |-> FALSE,
  ended    |-> FALSE,
  paused   |-> TRUE,
  pending  |-> FALSE,
  count    |-> 0 (* Number of values currently processed *)
]

AsyncMapT == [
  type: { MASYNCMAP },
  closed: BOOLEAN,
  ended: BOOLEAN,
  paused: BOOLEAN,
  pending: BOOLEAN,
  count: 0..1
]

AsyncMapActivate ==
  \E i \in 2..Len(modules)-1 :
   LET source == modules[i-1]
       m == modules[i]
       sink == modules[i+1]
       frame == stack[1]
       method == frame[1]
       j == frame[2]
   IN /\ m.type = MASYNCMAP
      /\ Len(stack)=1
      /\ i = j
      /\ method = ACTIVEMODULE
      /\ m.pending
      /\ m.count > 0
      (* Call into callback created in asyncmap write *)
      /\ InvokeMethod(CALLBACK, j)
      /\ UNCHANGED<<modules>>

AsyncMapActivateReturn ==
  \E i \in 2..Len(modules)-1 :
   LET source == modules[i-1]
       m == modules[i]
       sink == modules[i+1]
       frame == stack[1]
       method == frame[1]
       j == frame[2]
   IN /\ m.type = MASYNCMAP
      /\ Len(stack)=1
      /\ i = j
      /\ method = ACTIVEMODULE
      /\ m.count = 0 (* Deactivate if no value to process *)
      /\ source.ended = m.closed
      /\ m.ended = sink.closed
      /\ \neg m.closed => m.paused = \neg source.pending
      /\ \neg m.ended => sink.paused = \neg m.pending
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>
      
AsyncMapResuming == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
   IN /\ m.type = MASYNCMAP
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ \/ /\ pcstack[1] = 0
            /\ modules' = [ modules EXCEPT ![i].paused = FALSE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pcstack[1] = 1
            /\ stack' = << <<RESUME, i-1>> >> \o stack
            /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
            /\ UNCHANGED<<modules>>
         \/ /\ pcstack[1] = 2
            /\ modules' = [ modules EXCEPT ![i].pending = /\ \/ source.pending 
                                                             \/ m.count > 0 
                                                          /\ \neg m.ended]
            /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<stack>>      

AsyncMapWriting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
   IN /\ m.type = MASYNCMAP
      /\ Len(stack)>0  
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] /= DONE
      /\ LET pc == pcstack[1] 
         IN \/ /\ pc = 0
               /\ modules' = [ modules EXCEPT ![i].paused = TRUE ]
               /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
               /\ UNCHANGED<<stack>>
            \/ /\ pc = 1
               /\ modules' = [ modules EXCEPT ![i].count = 1 ]
               /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
               /\ UNCHANGED<<stack>>  
            \/ /\ pc = 2             
              (* Finish writing before executing the asynchronous callback *)
               /\ modules' = [ modules EXCEPT ![i].pending = m.paused ]  
               /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
               /\ UNCHANGED<<stack>>  


AsyncMapWriteReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MASYNCMAP
      /\ Len(stack)>0 
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>
      
AsyncMapCallback ==
  \E i \in 1..Len(modules),
     status \in { WRITING, ENDED } :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
       pc == pcstack[1]
   IN /\ m.type = MASYNCMAP
      /\ Len(stack)>0  
      /\ stack[1][1]=CALLBACK
      /\ stack[1][2]=i 
      /\ \/ /\ pc = 0
            /\ modules' = [ modules EXCEPT ![i].ended = status = ENDED,
                                           ![i].pending = status /= ENDED ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<stack>>  
         \/ /\ pc = 1
            /\ modules' = [ modules EXCEPT ![i].count = 0 ]   
            /\ IF m.ended THEN
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<stack>> 
               ELSE
                 /\ stack' = << <<WRITE, i+1 >> >> \o stack
                 /\ pcstack' = << 0 >> \o [ pcstack EXCEPT ![1] = 5 ]
         
         (* Terminating *)
         \/ /\ pc = 2
            /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 3
            /\ IF \neg sink.closed THEN
                 /\ stack' = << <<CLOSE, i+1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] =  4 ]
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] =  4 ]
                 /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>>
         \/ /\ pc = 4
            /\ IF \neg source.ended THEN
                 /\ stack' = << <<ABORT, i-1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] =  DONE ]
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] =  DONE ]
                 /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>>                    
                 
         (* Post async writing *)
         \/ /\ pc = 5
            /\ IF m.ended THEN
                  pcstack' = [ pcstack EXCEPT ![1] = DONE ]
               ELSE
                  pcstack' = [ pcstack EXCEPT ![1] = 6 ]
            /\ UNCHANGED<<modules, stack>>
         \/ /\ pc = 6
            /\ IF \neg sink.closed /\ (sink.paused \/ m.paused) THEN
                 /\ modules' = [ modules EXCEPT ![i].pending = \neg sink.paused ]
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 7 ]
               ELSE 
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 7 ]
                 /\ UNCHANGED<<modules>>
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 7
            /\ IF /\ \neg source.ended 
                  /\ \neg source.pending 
                  /\ \neg sink.closed THEN
                 /\ modules' = [ modules EXCEPT ![i].paused = sink.paused ]
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 8 ]
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 8 ]
            /\ UNCHANGED<<stack>> 
         \/ /\ pc = 8
            /\ IF /\ \neg m.paused
                  /\ \neg sink.closed
                  /\ \neg sink.paused THEN
                 /\ stack' = << <<RESUME, i-1>> >> \o stack
                 /\ pcstack' = << 0 >> \o [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules,stack>>    

               
AsyncMapCallbackReturn == 
  \E i \in 2..Len(modules)-1 :
   LET source == modules[i-1]
       m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MASYNCMAP
      /\ Len(stack) >= 1
      /\ stack[1][1] = CALLBACK
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ m.closed = source.ended
      /\ \neg m.closed => m.paused = \neg source.pending
      /\ m.ended = sink.closed
      /\ \neg m.ended => sink.paused = \neg m.pending
      /\ m.ended = m.closed
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>      


AsyncMap == 
  \/ TransformerAborting(MASYNCMAP)
  \/ TransformerAbortReturn(MASYNCMAP)
  \/ TransformerClosing(MASYNCMAP)
  \/ TransformerCloseReturn(MASYNCMAP)
  \/ TransformerResumeReturn(MASYNCMAP)
  \/ AsyncMapActivate
  \/ AsyncMapActivateReturn
  \/ AsyncMapResuming
  \/ AsyncMapWriting
  \/ AsyncMapWriteReturn
  \/ AsyncMapCallback
  \/ AsyncMapCallbackReturn
  
-----------------------------------------------------------------------------
(* Transformer: Batch *)

CONSTANTS MBATCH

BatchInit(N) == [
  type     |-> MBATCH,
  closed   |-> FALSE,
  ended    |-> FALSE,
  paused   |-> TRUE,
  pending  |-> FALSE,
  i        |-> 0,
  max      |-> N
]

BatchT == [
  type: { MBATCH },
  closed:  BOOLEAN,
  ended:   BOOLEAN,
  paused:  BOOLEAN,
  pending: BOOLEAN,
  i:       Nat,
  max:     Nat \ {0}
]

BatchAborting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       source == modules[i-1]
   IN /\ m.type = MBATCH
      /\ Len(stack)>0  
      /\ stack[1][1] = ABORT
      /\ stack[1][2] = i
      /\ \/ /\ pcstack[1] = 0
            /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                           ![i].pending = FALSE,
                                           ![i].i = 0 ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED stack 
         \/ /\ pcstack[1] \in Nat /\ pcstack[1] >= 1
            /\ TransformerAborting(MBATCH)
         

BatchClosing ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       source == modules[i-1]
       pc == pcstack[1]
   IN /\ m.type = MBATCH
      /\ Len(stack)>0  
      /\ stack[1][1] = CLOSE
      /\ stack[1][2] = i          
      /\ \/ /\ pc = 0
            /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED stack
         \/ /\ pc = 1
            /\ IF \neg source.ended THEN
                 /\ stack' = << <<ABORT, i-1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules,stack>>  
         \/ /\ pc = 2
            /\ IF m.i = 0 THEN
                 /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                                ![i].pending = FALSE ]
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 4 ] 
                 /\ UNCHANGED<<stack>> 
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 5 ]
                 /\ UNCHANGED<<modules,stack>>                        
         \/ /\ pc = 4
            /\ IF \neg sink.closed THEN
                 /\ stack' = << <<CLOSE, i+1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules,stack>>         
         \/ /\ pc = 5
            /\ IF /\ m.pending THEN
                 /\ stack' = << <<RESUME, i>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules>>
               ELSE 
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules,stack>>
                 
BatchCloseReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
   IN /\ m.type = MBATCH
      /\ source.ended
      /\ m.closed
      /\ m.ended = sink.closed
      /\ Len(stack)>0  
      /\ stack[1][1] = CLOSE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE      
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

BatchResuming == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
       pc == pcstack[1]
   IN /\ m.type = MBATCH
      /\ Len(stack)>0  
      /\ stack[1][1]=RESUME
      /\ stack[1][2]=i
      /\ \/ /\ pcstack[1] = 0
            /\ \neg sink.paused 
            /\ \neg m.ended  
            /\ IF \neg m.closed THEN
                   modules' = [ modules EXCEPT ![i].paused = FALSE ]
               ELSE 
                   UNCHANGED<<modules>>
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 1
            /\ IF m.i >= m.max THEN
                 /\ stack' = << <<WRITE, i+1>> >> \o stack
                 /\ modules' = [ modules EXCEPT ![i].i = 0 ]
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules,stack>>            
         \/ /\ pc = 2   
            /\ IF \neg m.ended THEN
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
                 /\ UNCHANGED<<modules,stack>>
               ELSE 
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 5] 
                 /\ UNCHANGED<<modules,stack>>      
         \/ /\ pc = 3
            /\ IF \neg source.ended /\ \neg source.pending THEN 
                  /\ stack' = << <<RESUME, i-1>> >> \o stack
                  /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 4 ]
               ELSE
                  /\ pcstack' = [ pcstack EXCEPT ![1] = 4 ]
                  /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>>
         \/ /\ pc = 4
            /\ modules' = [ modules EXCEPT ![i].pending = /\ \/ source.pending 
                                                             \/ m.pending
                                                          /\ \neg sink.paused]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 5 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 5
            /\ IF \neg source.ended THEN
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules,stack>>
               ELSE IF \neg sink.closed /\ \neg sink.paused /\ m.i > 0 THEN
                  /\ modules' = [ modules EXCEPT ![i].i = 0 ]
                  /\ stack' = << <<WRITE, i+1>> >> \o stack
                  /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 6 ]
               ELSE 
                  /\ pcstack' = [ pcstack EXCEPT ![1] = 6 ]
                  /\ UNCHANGED<<modules,stack>>
         \/ /\ pc = 6
            /\ IF m.ended THEN
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
               ELSE
                  /\ pcstack' = [ pcstack EXCEPT ![1] = 7 ]
            /\ UNCHANGED<<modules,stack>>
         \/ /\ pc = 7
            /\ IF m.i = 0 THEN
                  /\ stack' = << <<ABORT, i>> >> \o stack
                  /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
               ELSE
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>> 

BatchResumeReturn == 
  \E i \in 1..Len(modules) :
   LET source == modules[i-1]
       m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MBATCH
      /\ source.ended = m.closed
      /\ \neg m.closed => m.paused = \neg source.pending
      /\ m.ended = sink.closed
      /\ \neg m.ended => sink.paused = \neg m.pending
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>  

BatchWriting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
       pc == pcstack[1]
   IN /\ m.type = MBATCH
      /\ Len(stack)>0  
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ \/ /\ pc = 0
            /\ modules' = [ modules EXCEPT ![i].i = m.i+1 ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ] 
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 1
            /\ IF \neg sink.paused /\ \neg m.ended /\ m.i >= m.max THEN
                 /\ stack' = << <<WRITE, i+1>> >> \o stack
                 /\ modules' = [ modules EXCEPT ![i].i = 0 ]
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules,stack>>
         \/ /\ pc = 2
            /\ modules' = [ modules EXCEPT ![i].paused = sink.paused /\ m.i >= m.max ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 3
            /\ IF source.pending THEN
                 /\ modules' = [ modules EXCEPT ![i].pending = \neg sink.paused ]
               ELSE
                 /\ UNCHANGED<<modules>>
            /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<stack>>
                

BatchWriteReturn ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MBATCH
      /\ Len(stack)>0 
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

Batch == 
  \/ BatchAborting
  \/ TransformerAbortReturn(MBATCH)
  \/ BatchClosing
  \/ BatchCloseReturn
  \/ BatchResuming
  \/ BatchResumeReturn
  \/ BatchWriting
  \/ BatchWriteReturn

-----------------------------------------------------------------------------
(* Transformer: Filter *)

CONSTANTS MFILTER

FilterInit == [
  type     |-> MFILTER,
  closed   |-> FALSE,
  ended    |-> FALSE,
  paused   |-> TRUE,
  pending  |-> FALSE
]

FilterT == [
  type: { MFILTER },
  closed: BOOLEAN,
  ended: BOOLEAN,
  paused: BOOLEAN,
  pending: BOOLEAN
]

FilterWriting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
       pc == pcstack[1]
   IN /\ m.type = MFILTER
      /\ Len(stack)>0  
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] /= DONE
      /\ \/ /\ pc = 0
                  (* Filter predicate is TRUE: write value downstream *)
            /\ \/ /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 1 ]
                  /\ stack' = << <<WRITE, i+1>> >> \o stack
                  (* Filter predicate is FALSE: no downstream write *)
               \/ /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>>
         \/ /\ pc = 1
            /\ IF \neg source.pending THEN (* We are being written to synchronously *)
                 UNCHANGED <<modules>>     (* Do not change pending status *)
               ELSE 
                 modules' = [ modules EXCEPT ![i].pending = \neg sink.paused ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 2
            /\ modules' = [ modules EXCEPT ![i].paused = sink.paused ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<stack>>        

FilterWriteReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MFILTER
      /\ Len(stack)>0 
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

Filter == 
  \/ TransformerAborting(MFILTER)
  \/ TransformerAbortReturn(MFILTER)
  \/ TransformerClosing(MFILTER)
  \/ TransformerCloseReturn(MFILTER)
  \/ TransformerResuming(MFILTER)
  \/ TransformerResumeReturn(MFILTER)
  \/ FilterWriting
  \/ FilterWriteReturn


-----------------------------------------------------------------------------
(* Transformer: Increment *)

CONSTANTS MINC

IncInit == [
  type     |-> MINC,
  closed   |-> FALSE,
  ended    |-> FALSE,
  paused   |-> TRUE,
  pending  |-> FALSE
]

IncT == [
  type: { MINC },
  closed: BOOLEAN,
  ended: BOOLEAN,
  paused: BOOLEAN,
  pending: BOOLEAN
]

IncWriting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
       pc == pcstack[1]
   IN /\ m.type = MINC
      /\ Len(stack)>0  
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pc /= DONE
      /\ \/ /\ pc = 0
            /\ stack' = << <<WRITE, i+1>> >> \o stack
            /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<modules>>
         \/ /\ pc = 1
            /\ IF \neg source.pending THEN (* We are being written to synchronously *)
                  UNCHANGED <<modules>>     (* Do not change pending status *)
               ELSE 
                  modules' = [ modules EXCEPT ![i].pending = \neg sink.paused ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 2
            /\ modules' = [ modules EXCEPT ![i].paused = sink.paused ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<stack>>             

IncWriteReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MINC
      /\ Len(stack)>0 
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

Inc == 
  \/ TransformerAborting(MINC)
  \/ TransformerAbortReturn(MINC)
  \/ TransformerClosing(MINC)
  \/ TransformerCloseReturn(MINC)
  \/ TransformerResuming(MINC)
  \/ TransformerResumeReturn(MINC)
  \/ IncWriting
  \/ IncWriteReturn

-----------------------------------------------------------------------------
(* Transformer: Flatten *)

CONSTANTS MFLATTEN

FlattenInit == [
  type     |-> MFLATTEN,
  closed   |-> FALSE,
  ended    |-> FALSE,
  paused   |-> TRUE,
  pending  |-> FALSE,
  count    |-> 0
]

FlattenT == [
  type: { MFLATTEN },
  closed:  BOOLEAN,
  ended:   BOOLEAN,
  paused:  BOOLEAN,
  pending: BOOLEAN,
  count:   Nat
]

FlattenClosing ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       source == modules[i-1]
       pc == pcstack[1]
   IN /\ m.type = MFLATTEN
      /\ Len(stack)>0  
      /\ stack[1][1] = CLOSE
      /\ stack[1][2] = i          
      /\ \/ /\ pc = 0
            /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED stack
         \/ /\ pc = 1
            /\ IF \neg source.ended THEN
                 /\ stack' = << <<ABORT, i-1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules,stack>>                  
         \/ /\ pc = 2
            /\ IF m.count > 0 THEN
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules, stack>>
               ELSE 
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
                 /\ UNCHANGED<<modules,stack>>
         \/ /\ pc = 3
            /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                           ![i].pending = FALSE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 4 ] 
            /\ UNCHANGED<<stack>>       
         \/ /\ pc = 4
            /\ IF \neg sink.closed THEN
                 /\ stack' = << <<CLOSE, i+1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules,stack>>

FlattenCloseReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
   IN /\ m.type = MFLATTEN
      /\ source.ended
      /\ m.closed
      /\ m.ended = sink.closed
      /\ Len(stack)>0  
      /\ stack[1][1] = CLOSE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE      
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

FlattenResuming == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
       pc == pcstack[1]
   IN /\ m.type = MFLATTEN
      /\ Len(stack)>0  
      /\ stack[1][1]=RESUME
      /\ stack[1][2]=i
            (* While loop *)
      /\ \/ /\ pc = 0
            /\ IF \neg sink.closed /\ \neg sink.paused /\ m.count > 0 THEN
                 /\ stack' = << <<WRITE, i+1>> >> \o stack
                 /\ pcstack' = <<0>> \o pcstack
                 /\ modules' = [ modules EXCEPT ![i].count = m.count - 1 ]
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
                 /\ UNCHANGED<<modules,stack>>  
         \/ /\ pc = 1
            /\ IF m.ended THEN
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules,stack>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules,stack>>   
         \/ /\ pc = 2
            /\ IF \neg m.closed THEN
                 /\ modules' = [ modules EXCEPT ![i].paused = sink.paused \/ m.count > 0 ]
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
                 /\ UNCHANGED<<modules>>
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 3
            /\ IF m.count = 0 /\ source.ended THEN
                 /\ stack' = << <<ABORT, i>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 4 ]
                 /\ UNCHANGED<<modules, stack>>
         \/ /\ pc = 4
            /\ IF \neg m.paused /\ \neg source.pending THEN
                 /\ stack' = << <<RESUME, i-1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 5 ]
                 /\ UNCHANGED<<modules>>               
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<modules,stack>>
         \/ /\ pc = 5
            /\ modules' = [ modules EXCEPT ![i].pending = source.pending ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<stack>>

FlattenResumeReturn == 
  \E i \in 1..Len(modules) :
   LET source == modules[i-1]
       m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MFLATTEN
      /\ source.ended = m.closed
      /\ \neg m.closed => m.paused = \neg source.pending
      /\ m.ended = sink.closed
      /\ \neg m.ended => sink.paused = \neg m.pending
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>  

FlattenWriting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
       pc == pcstack[1]
   IN /\ m.type = MFLATTEN
      /\ Len(stack)>0  
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ \/ /\ pc = 0
            /\ \E count \in VALUES : modules' = [ modules EXCEPT ![i].count = m.count + count ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = IF /\ \neg sink.paused 
                                                     /\ m.count = 0 
                                                  THEN 2 
                                                  ELSE 1 ]
            /\ UNCHANGED<<stack>>
            (* General case *)
         \/ /\ pc = 1
            /\ stack' = << <<RESUME, i>> >> \o stack
            /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<modules>>
            (* Fast case *)
         \/ /\ pc = 2
            /\ IF \neg sink.paused /\ \neg m.ended /\ m.count > 0 THEN
                 /\ stack' = << <<WRITE, i+1>> >> \o stack
                 /\ modules' = [ modules EXCEPT ![i].count = m.count - 1 ]
                 /\ pcstack' = <<0>> \o pcstack
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
                 /\ UNCHANGED<<modules,stack>>
         \/ /\ pc = 3
            /\ pcstack' = [ pcstack EXCEPT ![1] = IF m.ended THEN DONE ELSE 4 ]
            /\ UNCHANGED<<modules, stack>>
         \/ /\ pc = 4
            /\ modules' = [ modules EXCEPT ![i].paused = sink.paused ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 5 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 5
            /\ IF source.pending THEN
                 /\ modules' = [ modules EXCEPT ![i].pending = \neg sink.paused ]
               ELSE
                 /\ UNCHANGED<<modules>>
            /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<stack>>
                

FlattenWriteReturn ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MFLATTEN
      /\ Len(stack)>0 
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

Flatten == 
  \/ TransformerAborting(MFLATTEN)
  \/ TransformerAbortReturn(MFLATTEN)
  \/ FlattenClosing
  \/ FlattenCloseReturn
  \/ FlattenResuming
  \/ FlattenResumeReturn
  \/ FlattenWriting
  \/ FlattenWriteReturn

-----------------------------------------------------------------------------
(* Transformer: Splitlines *)
(* We only model the parser, the second module is actually flatten. *)

CONSTANTS MSPLITLINES

SplitlinesInit == [
  type     |-> MSPLITLINES,
  closed   |-> FALSE,
  ended    |-> FALSE,
  paused   |-> TRUE,
  pending  |-> FALSE,
  buffered |-> FALSE
]

SplitlinesT == [
  type: { MSPLITLINES },
  closed: BOOLEAN,
  ended: BOOLEAN,
  paused: BOOLEAN,
  pending: BOOLEAN,
  buffered: BOOLEAN
]

SplitlinesAborting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       source == modules[i-1]
   IN /\ m.type = MSPLITLINES
      /\ Len(stack)>0  
      /\ stack[1][1] = ABORT
      /\ stack[1][2] = i
      /\ \/ /\ pcstack[1] = 0
            /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                           ![i].pending = FALSE,
                                           ![i].buffered = FALSE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED stack 
         \/ /\ pcstack[1] \in Nat /\ pcstack[1] >= 1
            /\ TransformerAborting(MSPLITLINES)

SplitlinesClosing ==
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
       source == modules[i-1]
       pc == pcstack[1]
   IN /\ m.type = MSPLITLINES
      /\ Len(stack)>0  
      /\ stack[1][1] = CLOSE
      /\ stack[1][2] = i          
      /\ \/ /\ pc = 0
            /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED stack
         \/ /\ pc = 1
            /\ IF \neg source.ended THEN
                 /\ stack' = << <<ABORT, i-1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules>>
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
                 /\ UNCHANGED<<modules,stack>>                  
         \/ /\ pc = 2
            /\ IF \neg m.buffered THEN
                 /\ modules' = [ modules EXCEPT ![i].ended = TRUE,
                                                ![i].pending = FALSE ]
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]             
               ELSE 
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 4 ] 
                 /\ UNCHANGED<<modules>>
            /\ UNCHANGED<<stack>>  
         \/ /\ pc = 3
            /\ IF \neg sink.closed THEN
                 /\ stack' = << <<CLOSE, i+1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<stack>> 
            /\ UNCHANGED<<modules>>
         \/ /\ pc = 4 
            /\ IF m.pending THEN
                 /\ stack' = << <<RESUME, i>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]               
               ELSE 
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>>

SplitlinesCloseReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
   IN /\ m.type = MSPLITLINES
      /\ source.ended
      /\ m.closed
      /\ m.ended = sink.closed
      /\ Len(stack)>0  
      /\ stack[1][1] = CLOSE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE      
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>
      
SplitlinesResuming == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
   IN /\ m.type = MSPLITLINES
      /\ Len(stack)>0  
      /\ stack[1][1]=RESUME
      /\ stack[1][2]=i
      /\ \/ /\ pcstack[1] = 0
            /\ \neg sink.paused 
            /\ \neg m.ended  
            /\ IF \neg m.closed THEN
                   modules' = [ modules EXCEPT ![i].paused = FALSE ]
               ELSE 
                   UNCHANGED<<modules>>
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pcstack[1] = 1
            /\ IF \neg source.ended /\ \neg source.pending THEN 
                  /\ stack' = << <<RESUME, i-1>> >> \o stack
                  /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
               ELSE
                  /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
                  /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>>
         \/ /\ pcstack[1] = 2
            /\ modules' = [ modules EXCEPT ![i].pending = source.pending ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pcstack[1] = 3
            /\ IF \neg source.ended THEN
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<modules,stack>>
               ELSE IF \neg sink.closed /\ \neg sink.paused /\ m.buffered THEN
                  /\ modules' = [ modules EXCEPT ![i].buffered = FALSE ]
                  /\ stack' = << <<WRITE, i+1>> >> \o stack
                  /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 4 ]
               ELSE 
                  /\ pcstack' = [ pcstack EXCEPT ![1] = 4 ]
                  /\ UNCHANGED<<modules,stack>>
         \/ /\ pcstack[1] = 4
            /\ IF m.ended THEN
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
               ELSE
                  /\ pcstack' = [ pcstack EXCEPT ![1] = 5 ]
            /\ UNCHANGED<<modules,stack>>
         \/ /\ pcstack[1] = 5
            /\ IF \neg m.buffered THEN
                  /\ stack' = << <<ABORT, i>> >> \o stack
                  /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
               ELSE
                  /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                  /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>> 

SplitlinesResumeReturn == 
  \E i \in 1..Len(modules) :
   LET source == modules[i-1]
       m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MSPLITLINES
      /\ source.ended = m.closed
      /\ \neg m.closed => m.paused = \neg source.pending
      /\ m.ended = sink.closed
      /\ \neg m.ended => sink.paused = \neg m.pending
      /\ Len(stack)>0  
      /\ stack[1][1] = RESUME
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>        

SplitlinesWriting == 
  \E i \in 1..Len(modules),
     buf \in BOOLEAN :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
       pc == pcstack[1]
   IN /\ m.type = MSPLITLINES
      /\ Len(stack) > 0  
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ \/ /\ pc = 0
            /\ stack' = << <<WRITE, i+1>> >> \o stack
            /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 1 ]
            /\ modules' = [ modules EXCEPT ![i].buffered = buf ]
         \/ /\ pc = 1
            /\ modules' = [ modules EXCEPT ![i].paused = sink.paused ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 2 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 2
            /\ IF source.pending THEN
                 /\ modules' = [ modules EXCEPT ![i].pending = \neg sink.paused ]
               ELSE 
                 /\ UNCHANGED<<modules>>
            /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<stack>>   
 

SplitlinesWriteReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MSPLITLINES
      /\ Len(stack)>0 
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

Splitlines == 
  \/ SplitlinesAborting
  \/ TransformerAbortReturn(MSPLITLINES)
  \/ SplitlinesClosing
  \/ SplitlinesCloseReturn
  \/ SplitlinesResuming
  \/ SplitlinesResumeReturn
  \/ SplitlinesWriting
  \/ SplitlinesWriteReturn

-----------------------------------------------------------------------------
(* Transformer: Take *)

CONSTANTS MTAKE

TakeInit(N) == [
  type     |-> MTAKE,
  closed   |-> FALSE,
  ended    |-> FALSE,
  paused   |-> TRUE,
  pending  |-> FALSE,
  i        |-> 0,
  max      |-> N
]

TakeT == [
  type: { MTAKE },
  closed: BOOLEAN,
  ended: BOOLEAN,
  paused: BOOLEAN,
  pending: BOOLEAN,
  i: Nat,
  max: Nat
]

TakeWriting == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       sink == modules[i+1]
       pc == pcstack[1]
   IN /\ m.type = MTAKE
      /\ Len(stack) > 0  
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] /= DONE 
      /\ \/ /\ pc = 0
            /\ IF m.i+1 > m.max THEN
                 /\ stack' = << <<CLOSE, i>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
               ELSE
                 /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
                 /\ UNCHANGED<<stack>> 
            /\ UNCHANGED<<modules>>     
         \/ /\ pc = 1
            /\ stack' = << <<WRITE, i+1>> >> \o stack
            /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = 2 ]
            /\ modules' = [ modules EXCEPT ![i].i = m.i + 1 ]
         \/ /\ pc = 2
            /\ IF \neg source.pending THEN (* We are being written to synchronously *)
                  UNCHANGED <<modules>>     (* Do not change pending status *)
               ELSE 
                  modules' = [ modules EXCEPT ![i].pending = \neg sink.paused ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 3 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 3
            /\ modules' = [ modules EXCEPT ![i].paused = sink.paused ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
            /\ UNCHANGED<<stack>>  

TakeWriteReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       sink == modules[i+1]
   IN /\ m.type = MTAKE
      /\ Len(stack)>0 
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

Take == 
  \/ TransformerAborting(MTAKE)
  \/ TransformerAbortReturn(MTAKE)
  \/ TransformerClosing(MTAKE)
  \/ TransformerCloseReturn(MTAKE)
  \/ TransformerResuming(MTAKE)
  \/ TransformerResumeReturn(MTAKE)
  \/ TakeWriting
  \/ TakeWriteReturn

-----------------------------------------------------------------------------
(* Consumer: Drain *)

CONSTANTS MDRAIN

DrainInit == [
  type     |-> MDRAIN,
  closed   |-> FALSE,
  paused   |-> FALSE
]

DrainT == [
  type: { MDRAIN },
  closed: BOOLEAN,
  paused: BOOLEAN
]

DrainActivating == 
   LET m == modules[Len(modules)]
       source == modules[Len(modules)-1]
       frame == stack[1]
       method == frame[1]
       j == frame[2]
   IN /\ m.type = MDRAIN
      /\ Len(stack)=1
      /\ j = Len(modules)
      /\ method = ACTIVEMODULE
      /\ \neg m.closed
      /\ InvokeMethod(CLOSE, j)
      /\ UNCHANGED<<modules>>

DrainClosing == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
       pc == pcstack[1]
   IN /\ m.type = MDRAIN
      /\ Len(stack)>0  
      /\ stack[1][1]=CLOSE
      /\ stack[1][2]=i
      /\ \/ /\ pc = 0
            /\ modules' = [ modules EXCEPT ![i].closed = TRUE ]
            /\ pcstack' = [ pcstack EXCEPT ![1] = 1 ]
            /\ UNCHANGED<<stack>>
         \/ /\ pc = 1
            /\ IF \neg source.ended THEN
                 /\ stack' = << <<ABORT, i-1>> >> \o stack
                 /\ pcstack' = <<0>> \o [ pcstack EXCEPT ![1] = DONE ]
               ELSE 
                 /\ pcstack' = [ pcstack EXCEPT ![1] = DONE ]
                 /\ UNCHANGED<<stack>>
            /\ UNCHANGED<<modules>>


DrainCloseReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
   IN /\ m.type = MDRAIN
      /\ Len(stack)>0  
      /\ stack[1][1] = CLOSE
      /\ stack[1][2] = i
      /\ pcstack[1] = DONE
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>

(* No writing implementation: just drop the value *)

DrainWriteReturn == 
  \E i \in 1..Len(modules) :
   LET m == modules[i]
       source == modules[i-1]
   IN /\ m.type = MDRAIN
      /\ Len(stack)>0  
      /\ stack[1][1] = WRITE
      /\ stack[1][2] = i
      /\ ReturnFromMethod
      /\ UNCHANGED<<modules>>
      
Drain == 
  \/ DrainActivating
  \/ DrainClosing
  \/ DrainCloseReturn
  \/ DrainWriteReturn

-----------------------------------------------------------------------------
Terminated ==
  /\ stack=(<<>>)
  /\ modules[1].ended
  /\ modules[Len(modules)].closed
  /\ \A i \in 2..Len(modules)-1 :
     LET m == modules[i]
     IN 
        /\ m.ended
        /\ m.closed

Asyncable == { MASYNCMAP }

Activate(i) ==
  /\ Len(stack) = 0
  /\ \neg Terminated
  /\ \/ /\ i \in 1..Len(modules)-1 
        /\ \neg modules[i].ended
        /\ modules[i].pending
        /\ modules[i].type \in Asyncable
        /\ InvokeMethod(ACTIVEMODULE, i)
     \/ /\ i \in 2..Len(modules)
        /\ \neg modules[i].closed
        /\ modules[i].paused
        /\ modules[i].type \in Asyncable
        /\ InvokeMethod(ACTIVEMODULE, i)
  /\ UNCHANGED<<modules>>

ActivateReturn == 
  /\ Len(stack) = 1
  /\ LET frame == stack[1]
         method == frame[1]
         i == frame[2]
         source == modules[Max(i-1, 1)]
         m == modules[i]
         sink == modules[Min(i+1, Len(modules))]
     IN /\ method = ACTIVEMODULE
        /\ m /= source => 
            (/\ source.ended = m.closed
             /\ \neg m.closed => m.paused = \neg source.pending)
        /\ m /= sink => 
            (/\ m.ended = sink.closed
             /\ \neg sink.closed => sink.paused = \neg m.pending)
        /\ ReturnFromMethod
        /\ UNCHANGED<<modules>>


StayTerminated ==
  (* Provide detection of deadlocks *)
  /\ Terminated
  /\ UNCHANGED vars
        
MTYPES == { MASYNCMAP, 
            MBATCH,
            MDRAIN, 
            MEMPTY, 
            MCOUNT,
            MCOUNTINF,
            MFILTER, 
            MINC,
            MFLATTEN,
            MSPLITLINES,
            MTAKE }      
TypeOK ==
  /\ \A i \in 1..Len(modules) : 
     /\ modules[i].type \in MTYPES => 
       /\ modules[i].type=MASYNCMAP   => modules[i] \in AsyncMapT
       /\ modules[i].type=MBATCH      => /\ modules[i] \in BatchT
                                         /\ modules[i].i <= modules[i].max
       /\ modules[i].type=MCOUNT      => modules[i] \in CountT
       /\ modules[i].type=MCOUNTINF   => modules[i] \in CountInfT
       /\ modules[i].type=MDRAIN      => modules[i] \in DrainT 
       /\ modules[i].type=MEMPTY      => modules[i] \in EmptyT
       /\ modules[i].type=MFILTER     => modules[i] \in FilterT
       /\ modules[i].type=MFLATTEN    => modules[i] \in FlattenT
       /\ modules[i].type=MINC        => modules[i] \in IncT
       /\ modules[i].type=MSPLITLINES => modules[i] \in SplitlinesT
       /\ modules[i].type=MTAKE       => modules[i] \in TakeT
  /\ Len(stack) = Len(pcstack)
  /\ \A j \in 1..Len(stack) :
    /\ Len(stack[j]) = 2
    /\ stack[j][1] \in { ABORT, CLOSE, RESUME, WRITE, CALLBACK, ACTIVEMODULE }
    /\ stack[j][2] \in 1..Len(modules)
    /\ pcstack[j] \in Nat \union { DONE, WRITTEN, ENDING }
    
Termination == <>[]Terminated

Producers    == { CountInit(I) : I \in VALUES } \union { EmptyInit } \union { CountInfInit }
Produce      == \/ Count
                \/ Empty
                \/ CountInf

Transformers ==  { AsyncMapInit,
                   FilterInit,
                   IncInit,
                   FlattenInit,
                   SplitlinesInit } \union
                 { TakeInit(I) : I \in VALUES } \union
                 { BatchInit(I) : I \in (VALUES \ {0}) }
                
Transform    == \/ AsyncMap
                \/ Batch
                \/ Filter
                \/ Inc
                \/ Flatten
                \/ Splitlines
                \/ Take
                \/ TransformerActivating
                
Consumers    == { DrainInit }
Consume      == Drain

Pipelines(N) ==
  LET RECURSIVE Helper(_) 
      Helper(I) == IF I=1 THEN { <<X>> : X \in Consumers }
                   ELSE LET S == IF I=N THEN Producers
                                 ELSE Transformers
                        IN { <<X[1]>> \o X[2] : X \in (S \X Helper(I-1)) }                     
  IN Helper(N)
    
Init == 
   \E n \in 2..MAXPORTS+1 :
    /\ modules \in Pipelines(n)
    /\ stack = << <<ACTIVEMODULE, n-1>> >>
    /\ pcstack = <<0>>
  
Next ==
  \/ Produce
  \/ Transform
  \/ Consume
  \/ StayTerminated 
  \/ \E i \in 1..Len(modules) : Activate(i)
  \/ ActivateReturn

  
Spec == Init /\ [][Next]_vars

FairSpec == /\ Spec 
            /\ WF_vars(Next) 
            /\ SF_vars(AsyncMapActivate)
            /\ SF_vars(Activate(1))
            /\ SF_vars(Activate(2))
            /\ SF_vars(Activate(3))
            /\ SF_vars(Activate(4)) 

=============================================================================
\* Modification History
\* Last modified Sun Jun 28 18:49:05 CEST 2026 by lavoie
\* Created Thu Apr 09 12:25:58 CEST 2026 by lavoie
