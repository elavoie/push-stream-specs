------- MODULE PushStreamCrossPortRestrictionsRefinesAbstractModules -------
EXTENDS PushStreamCrossPortRestrictions
CONSTANTS PRODUCER, CONSUMER, TRANSFORMER

toModules == 
  CASE Len(inputs) = 1 -> << [ type    |-> PRODUCER,
                               ended   |-> outputs[1].ended,
                               pending |-> outputs[1].pending ],
                             [ type |-> CONSUMER,
                               closed |-> inputs[1].closed, 
                               paused |-> inputs[1].paused] >>
                  
    [] Len(inputs) = 2 -> << [ type    |-> PRODUCER,
                               ended   |-> outputs[1].ended,
                               pending |-> outputs[1].pending ],
                             [ type    |-> TRANSFORMER,
                               closed  |-> inputs[1].closed,
                               ended   |-> outputs[2].ended,
                               paused  |-> inputs[1].paused,
                               pending |-> outputs[2].pending ],
                             [ type |-> CONSUMER,
                               closed |-> inputs[2].closed, 
                               paused |-> inputs[2].paused] >>
                 
    [] Len(inputs) = 3 -> << [ type    |-> PRODUCER,
                               ended   |-> outputs[1].ended,
                               pending |-> outputs[1].pending ],
                             [ type    |-> TRANSFORMER,
                               closed  |-> inputs[1].closed,
                               ended   |-> outputs[2].ended,
                               paused  |-> inputs[1].paused,
                               pending |-> outputs[2].pending ],
                             [ type    |-> TRANSFORMER,
                               closed  |-> inputs[2].closed,
                               ended   |-> outputs[3].ended,
                               paused  |-> inputs[2].paused,
                               pending |-> outputs[3].pending ],   
                             [ type |-> CONSUMER,
                               closed |-> inputs[3].closed, 
                               paused |-> inputs[3].paused] >>                  
              
AbstractModules == 
   INSTANCE PushStreamAbstractModules WITH modules <- toModules,
                                           stack <- activationStack
THEOREM FairSpecC => AbstractModules!FairSpec
=============================================================================
\* Modification History
\* Last modified Tue May 19 09:07:30 CEST 2026 by lavoie
\* Created Tue May 19 08:56:38 CEST 2026 by lavoie
