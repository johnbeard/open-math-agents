import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos835.erdos_835.variants.johnson.R2.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos835.erdos_835.variants.johnson.R2.H1.R1.H1.R1.H1.R1

/-- Two to the k is at most the middle binomial coefficient of 2k+1.

The induction step uses Pascal twice: choosing k+1 from 2k+3 splits into
choosing k and k+1 from 2k+2, and each of those is at least choosing k from 2k+1. -/
theorem OMA.solution :
    OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec : (2 * (k + 1) + 1).choose (k + 1)
        = (2 * k + 2).choose k + (2 * k + 2).choose (k + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega, Nat.choose_succ_succ]
    have h1 : (2 * k + 1).choose k ≤ (2 * k + 2).choose k :=
      Nat.choose_le_choose k (by omega)
    have h2 : (2 * k + 1).choose k ≤ (2 * k + 2).choose (k + 1) := by
      rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
    rw [pow_succ, hrec]
    nlinarith
