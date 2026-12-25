import StaticUniqueness.Main
open StaticUniqueness
-- the theorem, with positive mass rigidity as an explicit hypothesis
#check @static_black_hole_uniqueness
#print axioms static_black_hole_uniqueness
#print axioms static_black_hole_uniqueness_areal
#print axioms static_spacetime_uniqueness
-- unconditional parts
#print axioms StaticVacuumBlackHole.mass_pos
#print axioms StaticVacuumBlackHole.V_lt_one
#print axioms StaticVacuumBlackHole.christoffel_horizon_eq_zero
#print axioms StaticVacuumBlackHole.gPlus_hasADMMass_zero
#print axioms StaticVacuumBlackHole.gMinus_asymptotic
#print axioms StaticVacuumBlackHole.isScalarFlat_gPlus
#print axioms StaticVacuumBlackHole.isScalarFlat_gMinus
#print axioms isSchwarzschildSlice_of_flat
-- checks of the definitions
#print axioms exists_schwarzschild
#print axioms ricciFlat_staticMetric_iff
#print axioms ricci_changeCoord
