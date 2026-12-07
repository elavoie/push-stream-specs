---- MODULE MC ----
EXTENDS PushStreamIOP2RefinesPorts, TLC

\* CONSTANT definitions @modelParameterConstants:3MAXPORTS
const_1778742298709623000 == 
2
----

\* PROPERTY definition @modelCorrectnessProperties:0
prop_1778742298709624000 ==
PSPorts!FairSpec
----
\* PROPERTY definition @modelCorrectnessProperties:1
prop_1778742298709625000 ==
PSPorts!Gracefulness
----
=============================================================================
\* Modification History
\* Created Thu May 14 09:04:58 CEST 2026 by lavoie
