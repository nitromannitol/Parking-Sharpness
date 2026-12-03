import Parking.Support.ScenerySupportedFunctional
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Operator norm for fixed-support scenery pairings

The continuous dual carries the operator norm induced by the norm on supported tests.
-/

noncomputable section
namespace Parking

/-- The supported-test topology agrees with the topology induced by its norm. -/
theorem scenerySupportedTests_topology_eq (d : ℕ) (B : ℝ) :
    (inferInstance : TopologicalSpace (scenerySupportedTests d B)) =
      (Submodule.normedAddCommGroup (scenerySupportedTests d B)).toUniformSpace.toTopologicalSpace := by
  with_unfolding_all rfl

/-- The operator norm on the existing continuous-dual carrier. -/
@[instance_reducible] noncomputable def scenerySupportedDualNormed (d : ℕ) (B : ℝ) :
    NormedAddCommGroup (scenerySupportedTests d B →L[ℝ] ℝ) := by
  with_unfolding_all
    exact ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := scenerySupportedTests d B) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

local instance (d : ℕ) (B : ℝ) : NormedAddCommGroup (scenerySupportedTests d B →L[ℝ] ℝ) :=
  scenerySupportedDualNormed d B

/-- The operator norm controls every supported-test evaluation. -/
theorem scenerySupportedDual_le_opNorm {d : ℕ} {B : ℝ}
    (L : scenerySupportedTests d B →L[ℝ] ℝ) (f : scenerySupportedTests d B) :
    ‖L f‖ ≤ ‖L‖ * ‖f‖ := by
  with_unfolding_all
    exact ContinuousLinearMap.le_opNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := scenerySupportedTests d B) (F := ℝ) (σ₁₂ := RingHom.id ℝ) L f

end Parking
