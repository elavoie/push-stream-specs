-------------------------- MODULE PushStreamPortsLeniency ------------------
EXTENDS Naturals, Sequences, PushStreamPorts

----------------------------------------------------------------------------
(* State Machine Safety Specification *)

(* Implies all init states are TypeOK *)
LInit == \E n \in 1..MAXPORTS : ports \in [ 1..n -> STATES ]

LNext == \E i \in 1..Len(ports) :
    IF \neg ports[i] \in { TERMINATING, TERMINATED }
    THEN ports' = [ ports EXCEPT ![i] = TERMINATING ]
    ELSE UNCHANGED ports
  
LSpec == LInit /\ [][LNext]_vars

----------------------------------------------------------------------------
(* Liveness Specification *)

LFairSpec == 
  /\ LSpec
  (* If we may take any action, we must take an action. *)
  /\ WF_vars(LNext) 

----------------------------------------------------------------------------
(* Properties *)

(* Ensures at least one possible action in PushStreamPorts!Next 
   results in terminating, from any state. *)
Leniency == [][Next]_vars 

=============================================================================
\* Modification History
\* Created Sun Nov 28 14:00:00 CEST 2026 by lavoie
