import Parking.Support.SceneryCompactPairingBound
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Scenery pairings on a fixed support

For a fixed positive scale and realization, scenery pairing is a continuous linear
functional on bounded continuous functions vanishing outside a fixed ball.
-/

open LatticeProb.Walk (sceneryBox)
open scoped BoundedContinuousFunction

noncomputable section
namespace Parking

/-- Bounded continuous functions vanishing outside the closed ball of radius `B`. -/
def scenerySupportedTests (d : ℕ) (B : ℝ) : Submodule ℝ ((Fin d → ℝ) →ᵇ ℝ) where
  carrier := {f | ∀ x, B < ‖x‖ → f x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    simp only [BoundedContinuousFunction.coe_smul, hf x hx, smul_zero]

/-- A supported test has pointwise support in the closed ball. -/
theorem scenerySupportedTests_support {d : ℕ} {B : ℝ}
    (f : scenerySupportedTests d B) (x : Fin d → ℝ) (hx : f.1 x ≠ 0) : ‖x‖ ≤ B := by
  exact le_of_not_gt (fun h => hx (f.2 x h))

/-- The fixed-sample scenery pairing as a continuous linear functional. -/
def scenePairSupported {d : ℕ} {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (w : Data d) : scenerySupportedTests d B →L[ℝ] ℝ := by
  let L : scenerySupportedTests d B →ₗ[ℝ] ℝ :=
    { toFun := fun f => scenePair w R f.1
      map_add' := by
        intro f g
        exact (scenePair_compact_box_linear hB hR w).2.1 f.1 g.1
          (scenerySupportedTests_support f) (scenerySupportedTests_support g)
      map_smul' := by
        intro c f
        exact (scenePair_compact_box_linear hB hR w).2.2 f.1 c
          (scenerySupportedTests_support f) }
  have hL : ∀ f, ‖L f‖ ≤ (R ^ (-(d : ℝ) / 2) *
      (∑ y ∈ sceneryBox d B R, |confReal w y|)) * ‖f‖ := by
    intro f
    change |scenePair w R f.1| ≤ (R ^ (-(d : ℝ) / 2) *
      (∑ y ∈ sceneryBox d B R, |confReal w y|)) * ‖f.1‖
    exact abs_scenePair_le_box_sum hB hR w f.1 (scenerySupportedTests_support f)
      (fun x => by simpa only [← Real.norm_eq_abs] using f.1.norm_coe_le_norm x)
  refine ⟨L, ?_⟩
  exact AddMonoidHomClass.continuous_of_bound L
    (R ^ (-(d : ℝ) / 2) * (∑ y ∈ sceneryBox d B R, |confReal w y|)) hL

@[simp] theorem scenePairSupported_apply {d : ℕ} {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (w : Data d) (f : scenerySupportedTests d B) :
    scenePairSupported hB hR w f = scenePair w R f.1 := rfl

end Parking
