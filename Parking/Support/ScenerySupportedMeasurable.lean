import Parking.Support.ScenerySupportedFunctional

/-!
# Finite sums of supported scenery evaluations

The supported scenery functional is a finite linear combination of evaluations.
-/

open LatticeProb.Walk (sceneryBox)
open LatticeProb
open scoped BoundedContinuousFunction

noncomputable section
namespace Parking

/-- Evaluation on the fixed-support test space. -/
def scenerySupportedEval {d : ℕ} {B : ℝ} (x : Fin d → ℝ) :
    scenerySupportedTests d B →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (scenerySupportedTests d B).subtypeL

/-- The supported scenery pairing is a finite sum of evaluation functionals. -/
theorem scenePairSupported_eq_sum {d : ℕ} {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (w : Data d) :
    scenePairSupported hB hR w =
      ∑ y ∈ sceneryBox d B R,
        (R ^ (-(d : ℝ) / 2) * confReal w y) •
          scenerySupportedEval (fun j => (y j : ℝ) / R) := by
  ext f
  rw [scenePairSupported_apply, (scenePair_compact_box_linear hB hR w).1 f.1
    (scenerySupportedTests_support f)]
  simp only [sum_apply, smul_apply,
    scenerySupportedEval, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    BoundedContinuousFunction.evalCLM_apply, smul_eq_mul, mul_assoc]

end Parking
