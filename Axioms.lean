import ZerothLaw
import Birkhoff
import EV.Main
import LP.Main
import KerrModeStability
import Smarr
import StaticUniqueness.Main
import Hawking.Main
import TrappedSurfaceFormation
import EulerShock.All
import KerrCauchyHorizon
import EinsteinVlasov.Main
import BDNK.Main
import BDNK.Shock.Consequences
import BDNK.Shock.E1.Consequences
import BDNK.Uniform.Exist

/-!
Prints the axioms used by the main theorems of every folder. After `lake build`, run
`lake env lean Axioms.lean`. Each line should list only `propext`, `Classical.choice` and
`Quot.sound`.
-/

-- Proved
#print axioms ZerothLaw.zeroth_law
#print axioms Birkhoff.birkhoff
#print axioms EV.local_existence
#print axioms EV.uniqueness
#print axioms EV.continuation
#print axioms EV.maximal_solution
#print axioms EV.small_data_global
#print axioms LarsonPenston.larson_penston_collapse
#print axioms KerrModeStability.whiting_mode_stability
#print axioms KerrModeStability.scalar_mode_stability
#print axioms Smarr.KerrNewman.smarr_formula_geometric
#print axioms Smarr.OrientedSpacetime.smarr_formula
#print axioms Smarr.KerrNewman.isEinsteinMaxwellAt

-- Proved from stated hypotheses
#print axioms StaticUniqueness.static_black_hole_uniqueness
#print axioms Hawking.hawking_radiation
#print axioms ShortPulse.trappedSurfaceFormation_of_semiglobalExistence
#print axioms ShortPulse.exists_flat_development

-- Proved in part
#print axioms RelEuler.finite_lifespan
#print axioms RelEuler.finite_lifespan_nonexceptional
#print axioms RelEuler.exists_data_forming_shock
#print axioms KerrCH.kerr_extends_across_cauchyHorizon
#print axioms KerrCH.perturbed_kerr_extends_across_cauchyHorizon
#print axioms KerrCH.exists_perturbation_with_blowup
#print axioms EinsteinVlasov.minkowskiStability_of_globalDecay
#print axioms BDNK.bdnk_causality
#print axioms BDNK.bdnk_stronglyHyperbolic
#print axioms BDNK.bdnk_linear_wellPosed
#print axioms BDNK.bdnk_linear_stability
#print axioms BDNK.Shock.no_profile_of_strong_shock
#print axioms BDNK.Shock.no_stationary_solution_of_strong_shock
#print axioms BDNK.Shock.shock_exists
#print axioms BDNK.Shock.sharpFluid_causal
#print axioms BDNK.Shock.sharpFluid_quad
#print axioms BDNK.Shock.exists_smooth_profile
#print axioms BDNK.Shock.profile_unique
#print axioms BDNK.Shock.exists_stationary_solution
#print axioms BDNK.Uniform.exists_breakdown
#print axioms BDNK.Uniform.lifetime_le
#print axioms BDNK.Uniform.lower_bound_of_nonneg
