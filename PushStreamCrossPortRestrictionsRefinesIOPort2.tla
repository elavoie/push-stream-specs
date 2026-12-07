----------- MODULE PushStreamCrossPortRestrictionsRefinesIOPort2 -----------

EXTENDS PushStreamCrossPortRestrictions
                             
IOP == INSTANCE PushStreamInputOutputPorts2 
   
THEOREM FairSpecC => IOP!FairSpec

=============================================================================
\* Modification History
\* Last modified Tue May 19 09:23:41 CEST 2026 by lavoie
\* Created Tue May 19 09:21:48 CEST 2026 by lavoie
