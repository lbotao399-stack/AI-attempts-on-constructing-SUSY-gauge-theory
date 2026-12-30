import CompactGraphCore

open Step19Prep.HeatCore

-- HeatGraphProfiles
#print axioms Step19Prep.HeatCore.powerProfile
#print axioms Step19Prep.HeatCore.powerProfile_continuous
#print axioms Step19Prep.HeatCore.scalar_heatPower_bound
#print axioms Step19Prep.HeatCore.powerProfile_bound
#print axioms Step19Prep.HeatCore.powerProfile_zero_eq_heat
#print axioms Step19Prep.HeatCore.powerProfile_recurrence
#print axioms Step19Prep.HeatCore.heatPowerOp
#print axioms Step19Prep.HeatCore.heatPower_zero
#print axioms Step19Prep.HeatCore.heatPower_norm
#print axioms Step19Prep.HeatCore.heatPower_recurrence
#print axioms Step19Prep.HeatCore.heatPower_generator_step

-- EnergyGraphPowers
#print axioms Step19Prep.HeatCore.nextDomain
#print axioms Step19Prep.HeatCore.nextDomain_le
#print axioms Step19Prep.HeatCore.nextPower
#print axioms Step19Prep.HeatCore.nextPower_graph
#print axioms Step19Prep.HeatCore.nextPower_from_graph
#print axioms Step19Prep.HeatCore.energyPower
#print axioms Step19Prep.HeatCore.energyPower_zero_apply
#print axioms Step19Prep.HeatCore.energyPower_domain_anti
#print axioms Step19Prep.HeatCore.heat_power_graph
#print axioms Step19Prep.HeatCore.energySmoothDomain
#print axioms Step19Prep.HeatCore.heat_mem_smooth
#print axioms Step19Prep.HeatCore.energyPower_time_domain

-- CompactHeatWords
#print axioms Step19Prep.HeatCore.compact_backward_time
#print axioms Step19Prep.HeatCore.compact_plant_heat
#print axioms Step19Prep.HeatCore.compact_plant_smooth
#print axioms Step19Prep.HeatCore.compact_plant_graph_bound
#print axioms Step19Prep.HeatCore.compactPlantSpan
#print axioms Step19Prep.HeatCore.compactPlant_mem_span
#print axioms Step19Prep.HeatCore.compactPlantSpan_smooth
#print axioms Step19Prep.HeatCore.compactPlantSpan_time

-- CompactPlantDensity
#print axioms Step19Prep.HeatCore.compact_plant_tendsto
#print axioms Step19Prep.HeatCore.compactPlantSpan_dense

-- CompactGraphCore
#print axioms Step19Prep.HeatCore.compactPlant_graph_core
