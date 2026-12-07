---- MODULE MC ----
EXTENDS PushStreamModuleChecker, TLC

\* CONSTANT definitions @modelParameterConstants:13VALUES
const_1781164141262359000 == 
1..3
----

\* CONSTANT definitions @modelParameterConstants:15MAXPORTS
const_1781164141262360000 == 
2
----

\* CONSTRAINT definition @modelParameterContraint:0
constr_1781164141262361000 ==
\A i \in DOMAIN modules: modules[i].type \in { PRODUCER, TRANSFORMER, CONSUMER, MEMPTY, MCOUNT, MTAKE, MNONTERMTRANSF }
----
\* SPECIFICATION definition @modelBehaviorSpec:0
spec_1781164141262362000 ==
TerminatingSpecCheck3
----
\* PROPERTY definition @modelCorrectnessProperties:1
prop_1781164141262365000 ==
AbModules2!FairSpec
----
=============================================================================
\* Modification History
\* Created Thu Jun 11 09:49:01 CEST 2026 by lavoie
