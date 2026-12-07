TLA2TOOLS := tla2tools-1.7.4.jar
PDFGEN := java -cp $(TLA2TOOLS) tla2tex.TLA -shade -nops -latexCommand pdflatex -latexOutputExt pdf 

SRCSPEC = PushStreamPorts.tla \
          PushStreamPortsLeniency.tla \
          PushStreamInputOutputPorts2.tla \
          PushStreamIOP2RefinesPorts.tla \
          PushStreamIOP2Leniency.tla \
          PushStreamCrossPortRestrictions.tla \
          PushStreamCrossPortRestrictionsRefinesIOPort2.tla \
          PushStreamAbstractModules.tla \
          PushStreamAbstractModulesRefinesCrossPortRestrictions.tla \
          PushStreamCrossPortRestrictionsRefinesAbstractModules.tla \
          PushStreamModuleChecker.tla          

MCSPEC =  PushStreamPorts.toolbox/Model_1/MC.tla \
          PushStreamPortsLeniency.toolbox/Model_1/MC.tla \
          PushStreamInputOutputPorts2.toolbox/Model_1/MC.tla \
          PushStreamIOP2RefinesPorts.toolbox/Model_1/MC.tla \
          PushStreamIOP2Leniency.toolbox/Model_1/MC.tla \
          PushStreamCrossPortRestrictions.toolbox/Model_1/MC.tla \
          PushStreamCrossPortRestrictionsRefinesIOPort2.toolbox/Model_1/MC.tla \
          PushStreamAbstractModules.toolbox/Model_1/MC.tla \
          PushStreamAbstractModulesRefinesCrossPortRestrictions.toolbox/Model_1/MC.tla \
          PushStreamCrossPortRestrictionsRefinesAbstractModules.toolbox/Model_1/MC.tla \
          PushStreamModuleChecker.toolbox/Model_1/MC.tla          
 
TEXSPEC = $(SRCSPEC:.tla=.tex)
PDFSPEC = $(SRCSPEC:.tla=.pdf)

all: speccheck modcheck pdfs
	echo "Specs and Modules OK"

mcspec: $(MCSPEC)

clean-pdfs: $(PDFSPEC)
	rm $(PDFSPEC) 

pdfs: $(PDFSPEC) texs

texs: $(TEXSPEC) $(SRCSPEC) 

%.tex: %.tla
	$(PDFGEN) $<

%.pdf: %.tex
	pdflatex $<

PORTS := PushStreamPorts
PORTSSPEC := $(PORTS).tla
PORTSMODEL := $(PORTS).toolbox/Model_1

ports: $(PORTSSPEC)
	@echo '************************ Verifying abstract ports ******************************'
	java -jar $(TLA2TOOLS) -config $(PORTSMODEL)/MC.cfg $(PORTSMODEL)/MC.tla > mc-ports.log
	@echo "Report summary:"
	@cat mc-ports.log | grep 'Model checking completed'
	@cat mc-ports.log | grep 'Finished in'
	@cat mc-ports.log | grep -E '^[0-9]+ states generated,'
	@echo ""

LENIENCYPORTS := PushStreamPortsLeniency
LENIENCYPORTSSPEC := $(LENIENCYPORTS).tla
LENIENCYPORTSMODEL := $(LENIENCYPORTS).toolbox/Model_1

ports-leniency: $(LENIENCYPORTSSPEC)
	@echo '************************ Verifying abstract ports leniency *********************'
	java -jar $(TLA2TOOLS) -config $(LENIENCYPORTSMODEL)/MC.cfg $(LENIENCYPORTSMODEL)/MC.tla > mc-ports-leniency.log
	@echo "Report summary:"
	@cat mc-ports-leniency.log | grep 'Model checking completed'
	@cat mc-ports-leniency.log | grep 'Finished in'
	@cat mc-ports-leniency.log | grep -E '^[0-9]+ states generated,'
	@echo ""

IOPORTS := PushStreamInputOutputPorts2
IOPORTSSPEC := $(IOPORTS).tla
IOPORTSMODEL := $(IOPORTS).toolbox/Model_1

ioports: $(IOPORTSSPEC)
	@echo '************************ Verifying input-output ports **************************'
	java -jar $(TLA2TOOLS) -config $(IOPORTSMODEL)/MC.cfg $(IOPORTSMODEL)/MC.tla > mc-ioports.log
	@echo "Report summary:"
	@cat mc-ioports.log | grep 'Model checking completed'
	@cat mc-ioports.log | grep 'Finished in'
	@cat mc-ioports.log | grep -E '^[0-9]+ states generated,'
	@echo ""

IOPORTSREF := PushStreamIOP2RefinesPorts
IOPORTSREFSPEC := $(IOPORTSREF).tla
IOPORTSREFMODEL := $(IOPORTSREF).toolbox/Model_1

ioports-ref: $(IOPORTSREFSPEC)
	@echo '************************ Verifying ioports => abstract ports *******************'
	java -jar $(TLA2TOOLS) -config $(IOPORTSREFMODEL)/MC.cfg $(IOPORTSREFMODEL)/MC.tla > mc-ioports-ref.log
	@echo "Report summary:"
	@cat mc-ioports-ref.log | grep 'Model checking completed'
	@cat mc-ioports-ref.log | grep 'Finished in'
	@cat mc-ioports-ref.log | grep -E '^[0-9]+ states generated,'
	@echo ""

IOPORTSLENIENCY := PushStreamIOP2Leniency
IOPORTSLENIENCYSPEC := $(IOPORTSLENIENCY).tla
IOPORTSLENIENCYMODEL := $(IOPORTSLENIENCY).toolbox/Model_1

ioports-leniency: $(IOPORTSLENIENCYSPEC)
	@echo '************************ Verifying input-output ports leniency *****************'
	java -jar $(TLA2TOOLS) -config $(IOPORTSLENIENCYMODEL)/MC.cfg $(IOPORTSLENIENCYMODEL)/MC.tla > mc-ioports-leniency.log
	@echo "Report summary:"
	@cat mc-ioports-leniency.log | grep 'Model checking completed'
	@cat mc-ioports-leniency.log | grep 'Finished in'
	@cat mc-ioports-leniency.log | grep -E '^[0-9]+ states generated,'
	@echo ""

CROSSPORTS := PushStreamCrossPortRestrictions
CROSSPORTSSPEC := $(CROSSPORTS).tla
CROSSPORTSMODEL := $(CROSSPORTS).toolbox/Model_1

crossports: $(CROSSPORTSSPEC)
	@echo '************************ Verifying cross-port restrictions *********************'
	java -jar $(TLA2TOOLS) -config $(CROSSPORTSMODEL)/MC.cfg $(CROSSPORTSMODEL)/MC.tla > mc-crossports.log
	@echo "Report summary:"
	@cat mc-crossports.log | grep 'Model checking completed'
	@cat mc-crossports.log | grep 'Finished in'
	@cat mc-crossports.log | grep -E '^[0-9]+ states generated,'
	@echo ""

CROSSPORTSREF := PushStreamCrossPortRestrictionsRefinesIOPort2
CROSSPORTSREFSPEC := $(CROSSPORTSREF).tla
CROSSPORTSREFMODEL := $(CROSSPORTSREF).toolbox/Model_1

crossports-ref: $(CROSSPORTSREFSPEC)
	@echo '************************ Verifying cross-port restrictions => ioports **********'
	java -jar $(TLA2TOOLS) -config $(CROSSPORTSREFMODEL)/MC.cfg $(CROSSPORTSREFMODEL)/MC.tla > mc-crossports-ref.log
	@echo "Report summary:"
	@cat mc-crossports-ref.log | grep 'Model checking completed'
	@cat mc-crossports-ref.log | grep 'Finished in'
	@cat mc-crossports-ref.log | grep -E '^[0-9]+ states generated,'
	@echo ""

ABSMODULE := PushStreamAbstractModules
ABSMODULESPEC := $(ABSMODULE).tla
ABSMODULEMODEL := $(ABSMODULE).toolbox/Model_1

absmod: $(ABSMODULESPEC)
	@echo '************************ Verifying abstract modules ****************************'
	java -jar $(TLA2TOOLS) -config $(ABSMODULEMODEL)/MC.cfg $(ABSMODULEMODEL)/MC.tla > mc-absmod.log
	@echo "Report summary:"
	@cat mc-absmod.log | grep 'Model checking completed'
	@cat mc-absmod.log | grep 'Finished in'
	@cat mc-absmod.log | grep -E '^[0-9]+ states generated,'
	@echo ""

ABSMODULE_REF_CROSSPORTS := PushStreamAbstractModulesRefinesCrossPortRestrictions
ABSMODULE_REF_CROSSPORTS_SPEC := $(ABSMODULE_REF_CROSSPORTS).tla
ABSMODULE_REF_CROSSPORTS_MODEL := $(ABSMODULE_REF_CROSSPORTS).toolbox/Model_1

absmod-ref-crossports: $(ABSMODULE_REF_CROSSPORTS_SPEC)  
	@echo '************************ Verifying abstract modules => cross-port restr. *******'
	java -jar $(TLA2TOOLS) -config $(ABSMODULE_REF_CROSSPORTS_MODEL)/MC.cfg $(ABSMODULE_REF_CROSSPORTS_MODEL)/MC.tla > mc-absmod-ref-crossports.log
	@echo "Report summary:"
	@cat mc-absmod-ref-crossports.log | grep 'Model checking completed'
	@cat mc-absmod-ref-crossports.log | grep 'Finished in'
	@cat mc-absmod-ref-crossports.log | grep -E '^[0-9]+ states generated,'
	@echo ""

CROSSPORTS_REF_ABSMODULE := PushStreamCrossPortRestrictionsRefinesAbstractModules
CROSSPORTS_REF_ABSMODULE_SPEC := $(CROSSPORTS_REF_ABSMODULE).tla
CROSSPORTS_REF_ABSMODULE_MODEL := $(CROSSPORTS_REF_ABSMODULE).toolbox/Model_1

crossports-ref-absmod: $(CROSSPORTS_REF_ABSMODULE_SPEC)
	@echo '************************ Verifying cross-port restr. => abstract modules *******'
	java -jar $(TLA2TOOLS) -config $(CROSSPORTS_REF_ABSMODULE_MODEL)/MC.cfg $(CROSSPORTS_REF_ABSMODULE_MODEL)/MC.tla > mc-crossports-ref-absmod.log
	@echo "Report summary:"
	@cat mc-crossports-ref-absmod.log | grep 'Model checking completed'
	@cat mc-crossports-ref-absmod.log | grep 'Finished in'
	@cat mc-crossports-ref-absmod.log | grep -E '^[0-9]+ states generated,'
	@echo ""

absmod-equiv: crossports-ref-absmod absmod-ref-crossports 

CONCRETE_MODULES := PushStreamModules
CONCRETE_MODULES_SPEC := $(CONCRETE_MODULES).tla

MODULE_CHECKER := PushStreamModuleChecker
MODULE_CHECKER_SPEC := $(MODULE_CHECKER).tla
MODULE_CHECKER_MODEL := $(MODULE_CHECKER).toolbox/TerminateWhenTerminated/

modcheck: $(CONCRETE_MODULES_SPEC) $(MODULE_CHECKER_SPEC)
	@echo '************************ Verifying concrete modules ****************************'
	java -jar $(TLA2TOOLS) -config $(MODULE_CHECKER_MODEL)/MC.cfg $(MODULE_CHECKER_MODEL)/MC.tla > mc-modcheck.log
	@echo "Report summary:"
	@cat mc-modcheck.log | grep 'Model checking completed'
	@cat mc-modcheck.log | grep 'Finished in'
	@cat mc-modcheck.log | grep -E '^[0-9]+ states generated,'
	@echo ""

speccheck: ports ports-leniency ioports crossports absmod ioports-ref ioports-leniency crossports-ref absmod-equiv mcspec
	echo "All Specs OK"

