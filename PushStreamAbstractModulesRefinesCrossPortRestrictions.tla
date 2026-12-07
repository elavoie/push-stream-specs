------- MODULE PushStreamAbstractModulesRefinesCrossPortRestrictions -------

EXTENDS PushStreamAbstractModules

CONSTANT MAXPORTS, NULL
-----------------------------------------------------------------------------
(* Refinement Mapping to Cross-Port Restrictions *)

Substack(M) ==
  LET ModuleFrame(f) == f \in M
  IN SelectSeq(stack, ModuleFrame)

ToActiveMethods ==
  LET Helper(A) == [ I \in DOMAIN A |-> A[I][1] ]
  IN [ J \in 1..Len(modules)-1 |-> 
      Helper(Substack({ <<ABORT, J>>, 
                        <<CLOSE, J+1>>, 
                        <<RESUME, J>>, 
                        <<WRITE, J+1>> })) ]

ToInputs == [ I \in 1..Len(modules)-1 |-> 
              [ paused |-> modules[I+1].paused,
                closed |-> modules[I+1].closed ] ]
              
ToOutputs == [ I \in 1..Len(modules)-1 |->
               [ ended   |-> modules[I].ended,
                 pending |-> modules[I].pending ] ]
  
ToActivationStack ==
  LET IS == 1..Len(modules)-1 
     Methods == 
     { <<ABORT,  I>>   : I \in IS } \union
     { <<CLOSE,  I+1>> : I \in IS } \union
     { <<RESUME, I>>   : I \in IS } \union
     { <<WRITE,  I+1>> : I \in IS } \union
     { <<ACTIVEMODULE, I>> : I \in 1..Len(modules) }
  IN Substack(Methods)

CrossPortRestr == INSTANCE PushStreamCrossPortRestrictions 
              WITH  inputs   <- ToInputs,
                    outputs  <- ToOutputs,
                    activeMethods  <- ToActiveMethods,
                    activationStack <- ToActivationStack
                                                       
THEOREM FairSpec => CrossPortRestr!FairSpec

=============================================================================
\* Modification History
\* Last modified Tue May 19 08:53:08 CEST 2026 by lavoie
\* Created Tue May 19 08:51:59 CEST 2026 by lavoie
