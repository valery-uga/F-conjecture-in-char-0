import RayInitialEntry
import RayInitialParams
import RayInitialTolerance

/-!
# From a tricolored triangle to the retained two-ray event

This file collects the finite-table part of Note K §2 and the scalar
estimates of Note D §6. All bounds concern the original finite table
or an explicit expansion of it.

## Normalization and entry

* MoveVertex.mass_allOn bounds the mass where an entire moving list on
  one side has constant color. MoveVertex.ground_second combines the two
  moves and the estimates for successful pairs. The latter estimates
  enter that theorem as the explicit hypothesis TwoRayHyp.
* Windows.Two.from_canonical reduces this remaining input to the axes
  of indices 0 and 1 in the normalized chart. RayInitial.unit_bound
  identifies the scalar construction's integer parameter for the
  required tolerance and pays for the chart in one E step.
* RayInitial.entry transports the core event to the larger table by
  actual injections at each value of an independent scalar. Its
  conclusion gives both inclusion of the two anchor amplitudes in
  the tested list and the product lower bound. RayInitial.pair_upper
  bounds the mass of the two-ray event by 2.

## Estimates on that event

* RayInitial.drop proves (8) under the finite list of dilations Step.
  RayStage.select, in the separate level-selection module, applies
  this bound simultaneously to two colors. RayCount.control_first and
  RayCount.control_second transport the resulting controls to other
  directions at the smaller table depth.
* RayInitial.Averages.of_controls restricts the controls to the scalar
  value 1, the intermediate laws and the interpolation law. The
  low and high losses are each at most 9η per ray. The flatness loss
  is at most δ per ray. RayInitial.Losses.inverse verifies the exact
  numerical budget.
* RayInitial.ten proves (10) on W using those controls and the product
  lower bound. RayInitial.enter extracts the colors, clear directions
  and positive row weight. RayInitial.exception bounds the loss from
  the eligibility test on each specified third direction.

The final word and direction counts use these statements in separate
modules. The results here are finite implications with their hypotheses
visible in Lean and do not assume global invariance of the table.
-/
#print axioms ConcreteF.MoveVertex.ground_second
#print axioms ConcreteF.Windows.Two.from_canonical
#print axioms ConcreteF.RayInitial.unit_bound
#print axioms ConcreteF.RayInitial.entry
#print axioms ConcreteF.RayInitial.pair_upper
#print axioms ConcreteF.RayInitial.drop
#print axioms ConcreteF.RayInitial.Averages.of_controls
#print axioms ConcreteF.RayInitial.Losses.inverse
#print axioms ConcreteF.RayInitial.ten
#print axioms ConcreteF.RayInitial.enter
#print axioms ConcreteF.RayInitial.exception
