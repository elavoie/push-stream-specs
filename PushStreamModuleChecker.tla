------------------------- MODULE PushStreamModuleChecker -------------------

EXTENDS Sequences, Naturals, FiniteSets, PushStreamModules
 
CONSTANT PRODUCER, CONSUMER, TRANSFORMER

AbModules == INSTANCE PushStreamAbstractModules

ActivateCheck(i) ==
  /\ Len(stack) = 0
  /\ \neg Terminated
  /\ \/ /\ i \in 1..Len(modules)-1 
        /\ \neg modules[i].ended
        /\ modules[i].pending
        /\ modules[i].type \in Asyncable \union { PRODUCER, TRANSFORMER }
        /\ InvokeMethod(ACTIVEMODULE, i)
     \/ /\ i \in 2..Len(modules)
        /\ \neg modules[i].closed
        /\ modules[i].paused
        /\ modules[i].type \in Asyncable \union { CONSUMER, TRANSFORMER }
        /\ InvokeMethod(ACTIVEMODULE, i)
  /\ UNCHANGED<<modules>>
 
InitCheck == 
  /\ \/ /\ MAXPORTS>=1
        /\ \E P \in Producers,
              C \in AbModules!Consumers : modules = <<P, C>> 
     \/ /\ MAXPORTS>=2
        /\ \E T \in Transformers,
              P \in AbModules!Producers,
              C \in AbModules!Consumers : modules = <<P, T, C>>
     \/ /\ MAXPORTS>=1
        /\ \E C \in Consumers,
              P \in AbModules!Producers: modules = <<P, C>> 
  /\ stack = << <<ACTIVEMODULE, Len(modules)-1>> >>
  /\ pcstack = <<0>>

NextCheck == 
  \/ Produce
  \/ Consume
  \/ Transform
  \/ StayTerminated 
  \/ \E i \in 1..Len(modules) : ActivateCheck(i)
  \/ ActivateReturn  
  (* Add management of pcstack for abstract modules *)
  \/ /\ AbModules!Next 
     /\ \/ /\ Len(stack') > Len(stack)
           /\ pcstack' = <<0>> \o pcstack
        \/ /\ Len(stack') = Len(stack)
           /\ pcstack' = pcstack
        \/ /\ Len(stack') < Len(stack)
           /\ pcstack' = Tail(pcstack)          
  
SpecCheck == InitCheck /\ [][NextCheck]_vars 

FairSpecCheck ==
  /\ SpecCheck
  /\ WF_vars(NextCheck)
  /\ SF_vars(AsyncMapActivate)
  /\ SF_vars(ActivateCheck(1)) 
  /\ SF_vars(ActivateCheck(2))
  /\ SF_vars(ActivateCheck(3))
  /\ SF_vars(AbModules!CUnpause /\ pcstack' = pcstack) 
  /\ SF_vars(AbModules!PAsyncWrite /\ pcstack' = pcstack) 
  
TerminatingSpecCheck ==  
  /\ FairSpecCheck 
  /\ Len(modules) >= 3 =>
     \/ SF_vars(AbModules!POutputEnd  /\ pcstack' = pcstack)
     \/ SF_vars(AbModules!CInputClose /\ pcstack' = pcstack) 
  /\ Len(modules) = 2 =>
     /\ SF_vars(AbModules!POutputEnd  /\ pcstack' = pcstack)
     /\ SF_vars(AbModules!CInputClose /\ pcstack' = pcstack)

TypeOKCheck == 
  /\ TypeOK 
  /\ \A i \in 1..Len(modules) : 
     /\ modules[i].type \in (MTYPES \union { PRODUCER, CONSUMER })
-----------------------------------------------------------------------------

ToAbstractModules == 
  LET RECURSIVE Helper(_)
      Helper(I) == 
        IF I=1 THEN << [ type    |-> PRODUCER,
                         ended   |-> modules[I].ended, 
                         pending |-> modules[I].pending  ] >> \o Helper(I+1)
                         
        ELSE IF I=Len(modules) THEN << [ type   |-> CONSUMER,
                                         closed |-> modules[I].closed,
                                         paused |-> modules[I].paused ] >>
                                         
        ELSE << [ type    |-> TRANSFORMER,
                  ended   |-> modules[I].ended,
                  closed  |-> modules[I].closed,
                  paused  |-> modules[I].paused,
                  pending |-> modules[I].pending ] >> \o Helper(I+1)
  IN Helper(1)  
       
ToAbstractStack ==
  LET RECURSIVE Helper(_)
      Helper(S) == IF S=(<<>>) THEN <<>>
                   ELSE IF 
                        LET F == Head(S)
                            S2 == Tail(S)
                            F2 == Head(S2)
                        IN \/ \neg F[1] \in { ABORT, 
                                              CLOSE, 
                                              RESUME, 
                                              WRITE, 
                                              ACTIVEMODULE } 
                          (* Ignore calls to methods from the same module *)
                           \/ /\ Len(S2) > 0
                              /\ F2[1] /= ACTIVEMODULE 
                              /\ F2[2] = F[2]
                        THEN Helper(Tail(S))
                        ELSE << <<Head(S)[1], Head(S)[2]>> >> \o 
                             Helper(Tail(S))
 IN Helper(stack)

AbModules2 == INSTANCE PushStreamAbstractModules WITH 
                modules <- ToAbstractModules,
                stack   <- ToAbstractStack

THEOREM FairSpecCheck => AbModules2!FairSpec                                              

=============================================================================
\* Modification History
\* Last modified Sun Jun 28 16:56:58 CEST 2026 by lavoie
\* Created Sat Apr 18 08:01:16 CEST 2026 by lavoie
