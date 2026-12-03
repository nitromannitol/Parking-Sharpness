import Parking.Support.SceneryCompactPairing

/-!
# Bounds for compactly supported scenery pairings

A compactly supported test function is bounded against the finite scenery mass
on its support box.
-/

open LatticeProb.Walk (sceneryBox)
open LatticeProb

noncomputable section
namespace Parking

/-- The absolute pairing is bounded by the box scenery mass times a uniform
bound for the test function. -/
theorem abs_scenePair_le_box_sum {d : ℕ} {B R C : ℝ}
    (hB : 0 < B) (hR : 0 < R) (w : Data d)
    (φ : (Fin d → ℝ) → ℝ) (hφ : ∀ x, φ x ≠ 0 → ‖x‖ ≤ B)
    (hC : ∀ x, |φ x| ≤ C) :
    |scenePair w R φ| ≤
      R ^ (-(d : ℝ) / 2) * (∑ y ∈ sceneryBox d B R, |confReal w y|) * C := by
  rw [(scenePair_compact_box_linear hB hR w).1 φ hφ]
  calc
    |∑ y ∈ sceneryBox d B R,
        R ^ (-(d : ℝ) / 2) * (confReal w y * φ (fun j => (y j : ℝ) / R))| ≤
      ∑ y ∈ sceneryBox d B R,
        |R ^ (-(d : ℝ) / 2) * (confReal w y * φ (fun j => (y j : ℝ) / R))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ sceneryBox d B R, R ^ (-(d : ℝ) / 2) * (|confReal w y| * C) := by
      apply Finset.sum_le_sum
      intro y hy
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)) (Real.rpow_nonneg hR.le _)
    _ = R ^ (-(d : ℝ) / 2) * (∑ y ∈ sceneryBox d B R, |confReal w y|) * C := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y hy
      ring

end Parking
