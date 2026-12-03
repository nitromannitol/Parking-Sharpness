import Parking.Support.ScenerySupportedNorm
import Parking.Support.ScenerySupportedMeasurable
import Parking.Support.UConcBridge

/-!
# Measurability of fixed-support scenery pairings

The supported scenery functional is Borel measurable for the operator norm.
-/

open LatticeProb.Walk (sceneryBox)
open LatticeProb

noncomputable section
namespace Parking

local instance (d : ℕ) (B : ℝ) : NormedAddCommGroup (scenerySupportedTests d B →L[ℝ] ℝ) :=
  scenerySupportedDualNormed d B

local instance (d : ℕ) (B : ℝ) : NormedSpace ℝ (scenerySupportedTests d B →L[ℝ] ℝ) := by
  with_unfolding_all
    exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := scenerySupportedTests d B) (F := ℝ) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

local instance (d : ℕ) (B : ℝ) : MeasurableSpace (scenerySupportedTests d B →L[ℝ] ℝ) :=
  borel (scenerySupportedTests d B →L[ℝ] ℝ)

local instance (d : ℕ) (B : ℝ) : BorelSpace (scenerySupportedTests d B →L[ℝ] ℝ) := ⟨rfl⟩

/-- The supported scenery functional is Borel measurable for the operator norm. -/
theorem measurable_scenePairSupported {d : ℕ} {B R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    Measurable (fun w : Data d => scenePairSupported hB hR w) := by
  let s := sceneryBox d B R
  let F : (s → ℝ) → (scenerySupportedTests d B →L[ℝ] ℝ) := fun c =>
    ∑ y : s, (R ^ (-(d : ℝ) / 2) * c y) •
      scenerySupportedEval (fun j => ((y.1 j : ℝ) / R))
  have hF : Continuous F := by
    dsimp only [F]
    apply continuous_finsetSum
    intro y hy
    with_unfolding_all
      exact (continuous_const.mul (continuous_apply y)).smul continuous_const
  have hc : Measurable (fun w : Data d => fun y : s => confReal w y) := by
    exact Measurable.of_eval fun y => (measurable_pi_apply y.1).comp measurable_confReal
  have heq : (fun w : Data d => scenePairSupported hB hR w) =
      fun w => F (fun y : s => confReal w y) := by
    funext w
    rw [scenePairSupported_eq_sum]
    dsimp only [F]
    exact (Finset.sum_coe_sort _ _).symm
  rw [heq]
  exact hF.measurable.comp hc

end Parking
