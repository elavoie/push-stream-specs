--------------------- MODULE PushStreamIOP2RefinesPorts ---------------------
EXTENDS Sequences, Naturals, PushStreamInputOutputPorts2

(*From PushStreamPorts *)
CONSTANTS RESUMABLE, PAUSED, PAUSING, TERMINATED, 
          TERMINATING, WRITING

(* Refinement Mapping from abstract input-output states to port states *)
PortState(I,O,A) ==
  CASE /\ \neg I.closed /\ \neg I.paused /\ \neg O.ended 
       /\ A = <<>> /\ \neg O.pending                    -> RESUMABLE
       
    [] /\ \neg I.closed /\ I.paused      /\ \neg O.ended 
       /\ A = <<>> /\ \neg O.pending                    -> PAUSED 
    
    [] /\ \neg I.closed /\ I.paused      /\ \neg O.ended 
       /\ \/ A = <<>>
          \/ A = <<WRITE>>
          \/ A = <<RESUME>>
          \/ A = <<WRITE,RESUME>>           -> PAUSING
  
    [] /\ I.closed /\ O.ended 
       /\ A = <<>> /\ \neg O.pending                  -> TERMINATED
       
    [] \/ I.closed \/ O.ended 
       \/ (Len(A) > 0 /\ (A[1]=ABORT \/ A[1]=CLOSE))   
                                            -> TERMINATING
    
    [] /\ \neg I.closed /\ \neg I.paused /\ \neg O.ended 
       /\ \/ A = <<>>              /\ O.pending
          \/ A = <<WRITE>>         /\ O.pending
          \/ A = <<RESUME>>
          \/ A = <<WRITE,RESUME>>  /\ \neg O.pending     
                                             -> WRITING

RECURSIVE IOToPorts(_, _,_)
IOToPorts(I,O,A) == IF I = <<>> /\ O = <<>> /\ A = <<>> THEN <<>>
                    ELSE <<PortState(Head(I), Head(O), Head(A))>> \o 
                           IOToPorts(Tail(I), Tail(O), Tail(A))

PSPorts == INSTANCE PushStreamPorts WITH ports <- IOToPorts(inputs, 
                                                            outputs, 
                                                            activeMethods)

THEOREM FairSpec => PSPorts!FairSpec

=============================================================================
\* Modification History
\* Last modified Wed May 13 16:34:56 CEST 2026 by lavoie
\* Created Wed Apr 22 08:12:17 CEST 2026 by lavoie
