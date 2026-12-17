--------------------- MODULE PushStreamIOP2Leniency -------------------------
EXTENDS Sequences, Naturals, PushStreamInputOutputPorts2

(*From PushStreamPorts *)
CONSTANTS RESUMABLE, PAUSED, PAUSING, TERMINATED, 
          TERMINATING, WRITING

IOP2REF == INSTANCE PushStreamIOP2RefinesPorts

----------------------------------------------------------------------------
(* State Machine Safety Specification *)

LInit == \E n \in 1..MAXPORTS : 
         /\ inputs \in [ 1..n -> [ closed: BOOLEAN, paused: BOOLEAN ] ]
         /\ outputs \in [ 1..n -> [ ended: BOOLEAN, pending: BOOLEAN ] ]
         /\ activeMethods \in [ 1..n -> STACKSTATES ] 
         /\ TypeOK

LNext == 
    LET ports == IOP2REF!IOToPorts(inputs, outputs, activeMethods)
    IN \E i \in 1..Len(ports) :
        IF \neg ports[i] \in { TERMINATING, TERMINATED }
        THEN IF \/ /\ Len(activeMethods[i])=0 
                   /\ outputs[i].pending
                \/ /\ Len(activeMethods[i])>0
                   /\ activeMethods[i]=RESUME
             THEN
                \/ /\ outputs' = [ outputs EXCEPT ![i].ended = TRUE,
                                                  ![i].pending = FALSE ]
                   /\ UNCHANGED<<inputs, activeMethods>>
                \/ /\ activeMethods' = [ activeMethods EXCEPT ![i] = <<ABORT>> \o @]
                   /\ UNCHANGED<<inputs, outputs>> 
             ELSE IF \/ /\ Len(activeMethods[i])=0 
                        /\ \neg outputs[i].pending
                     \/ /\ Len(activeMethods[i])>0
                        /\ activeMethods[i]=WRITE
             THEN 
                \/ /\ inputs' = [ inputs EXCEPT ![i].closed = TRUE ]
                   /\ UNCHANGED<<inputs, activeMethods>>
                \/ /\ activeMethods' = [ activeMethods EXCEPT ![i] = <<CLOSE>> \o @]
                   /\ UNCHANGED<<inputs, outputs>> 
             ELSE UNCHANGED vars
        ELSE UNCHANGED vars
  
LSpec == LInit /\ [][LNext]_vars

----------------------------------------------------------------------------
(* Liveness Specification *)

LFairSpec == 
  /\ LSpec
  (* If we may take any action, we must take an action. *)
  /\ WF_vars(LNext) 

----------------------------------------------------------------------------
(* Properties *)

(* Ensures at least one possible action in PushStreamInputOutputPorts2!Next 
   results in terminating, from any state. *)
Leniency == [][Next]_vars 

=============================================================================
\* Modification History
\* Created Mon Nov 29 10:32:17 CEST 2026 by lavoie
