-------------------------- MODULE PushStreamPorts --------------------------
EXTENDS Naturals, Sequences

CONSTANTS MAXPORTS, PAUSED, PAUSING, RESUMABLE, 
          TERMINATING, TERMINATED, WRITING 
VARIABLE ports
vars == <<ports>>

(* Set of possible port states. *)
STATES == { PAUSED, PAUSING, RESUMABLE, 
            TERMINATING, TERMINATED, WRITING}

----------------------------------------------------------------------------
(* Possible Actions (State Machine Transitions) *)

(* The state of each port may change independently of that of the 
   other ports. Each transition thefore selects one of the available
   ports by asserting that "there exists one port in all possible ports 
   that fulfills the pre- and post-conditions to modify its state". *)
CompletePause == \E i \in 1..Len(ports) : 
  /\ ports[i] = PAUSING
  /\ ports' = [ ports EXCEPT ![i] = PAUSED ]  

CompleteTermination == \E i \in 1..Len(ports) : 
  /\ ports[i] = TERMINATING
  /\ ports' = [ ports EXCEPT ![i] = TERMINATED ]  

Pause == \E i \in 1..Len(ports) : 
  /\ ports[i] = WRITING
  /\ ports' = [ ports EXCEPT ![i] = PAUSING ]

Resume == \E i \in 1..Len(ports) :
  /\ ports[i] = RESUMABLE
  /\ ports' = [ ports EXCEPT ![i] = WRITING ]
  
Terminate == \E i \in 1..Len(ports) :
  /\ ports[i] \in { RESUMABLE, PAUSING, PAUSED, WRITING }
  /\ ports' = [ ports EXCEPT ![i] = TERMINATING ]
  
Unpause == \E i \in 1..Len(ports) :
  /\ ports[i] = PAUSED
  /\ ports' = [ ports EXCEPT ![i] = RESUMABLE ] 

(* Explicitly mentioning that staying terminated is a valid
   action allows us to use deadlock detection with TLC to check whether
   the state machine halted in any other state than TERMINATED. *)
StayTerminated ==
  \A i \in 1..Len(ports) :
  /\ ports[i] = TERMINATED
  /\ UNCHANGED<<ports>>











----------------------------------------------------------------------------
(* State Machine Safety Specification *)

TypeOK == 
  /\ MAXPORTS \in Nat
  /\ ports \in Seq(STATES)
  /\ Len(ports) <= MAXPORTS

(* In the initial state, all ports but the last are PAUSED,
   and the last is RESUMABLE. *)  
Init == 
  \E n \in 1..MAXPORTS :
  ports = [ i \in 1..n |-> IF i = n 
                           THEN RESUMABLE
                           ELSE PAUSED ]

Next == 
  \/ CompletePause
  \/ CompleteTermination
  \/ Pause
  \/ Resume
  \/ StayTerminated
  \/ Terminate
  \/ Unpause
  
Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------
(* Liveness Specification *)

FairSpec == 
  /\ Spec
  (* If we may take any action, we must take an action. *)
  /\ WF_vars(Next) 
  (* If we may terminate forever, we must eventually terminate. 
     Practically, this prevents TLC from reporting that alternating between
     pausing and writing infinitely often is a livelock (which is
     acceptable behaviour in practice). *)
  /\ WF_vars(Terminate) 

----------------------------------------------------------------------------
(* Liveness Properties *)

Gracefulness == <>[][ \A i \in 1..Len(ports) : ports[i]/=TERMINATING ]_vars








----------------------------------------------------------------------------
(* Safety Properties *)

Irreversibility == [][\A i \in 1..Len(ports) : 
                      /\ (ports[i]=TERMINATING => 
                          ports'[i] \in { TERMINATING, TERMINATED })
                      /\ (ports[i]=TERMINATED => 
                          ports'[i]=TERMINATED) ]_vars

=============================================================================
\* Modification History
\* Last modified Sun Nov 28 12:21:00 CEST 2026 by lavoie
\* Created Thu Apr 02 10:08:01 CEST 2026 by lavoie
