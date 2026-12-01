import OMAStatements.S_mo_302997
import Mathlib

namespace OMA.MO302997P

open scoped Matrix.Norms.Frobenius

lemma sq_norm_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma entry_le_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ Matrix.rowStochastic ℝ (Fin d))
    (i j : Fin d) : M i j ≤ 1 := by
  rw [← Matrix.sum_row_of_mem_rowStochastic hM i]
  exact Finset.single_le_sum (f := fun k => M i k)
    (fun k _ => Matrix.nonneg_of_mem_rowStochastic hM) (Finset.mem_univ j)

lemma norm_le_of_stoch {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin d)) : ‖M‖ ≤ Real.sqrt d := by
  rw [Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg d), sq_norm_eq]
  have h1 : ∀ i j, M i j ^ 2 ≤ M i j := by
    intro i j
    have h0 : 0 ≤ M i j := Matrix.nonneg_of_mem_rowStochastic hM
    have hle := entry_le_one hM i j
    nlinarith
  calc ∑ i, ∑ j, M i j ^ 2 ≤ ∑ i, ∑ j, M i j :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h1 i j))
    _ = ∑ i : Fin d, (1 : ℝ) :=
        Finset.sum_congr rfl (fun i _ => Matrix.sum_row_of_mem_rowStochastic hM i)
    _ = d := by simp

lemma tele {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Q ^ (n + 1) - P ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 1), Q ^ k * (Q - P) * P ^ (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hs : ∑ k ∈ Finset.range (n + 1), Q ^ k * (Q - P) * P ^ (n + 1 - k) =
        (∑ k ∈ Finset.range (n + 1), Q ^ k * (Q - P) * P ^ (n - k)) * P := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ, mul_assoc, mul_assoc, mul_assoc]
    rw [hs, ← ih, pow_succ Q (n + 1), pow_succ P (n + 1)]
    noncomm_ring

lemma bound1 {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin d))
    (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin d)) (n : ℕ) :
    ‖Q ^ n - P ^ n‖ ≤ n * d * ‖Q - P‖ := by
  cases n with
  | zero => simp
  | succ n =>
    rw [tele]
    calc ‖∑ k ∈ Finset.range (n + 1), Q ^ k * (Q - P) * P ^ (n - k)‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖Q ^ k * (Q - P) * P ^ (n - k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (d : ℝ) * ‖Q - P‖ := by
          apply Finset.sum_le_sum
          intro k _
          have hq := norm_le_of_stoch _ (pow_mem hQ k)
          have hp := norm_le_of_stoch _ (pow_mem hP (n - k))
          calc ‖Q ^ k * (Q - P) * P ^ (n - k)‖ ≤ ‖Q ^ k * (Q - P)‖ * ‖P ^ (n - k)‖ :=
                Matrix.frobenius_norm_mul _ _
            _ ≤ (‖Q ^ k‖ * ‖Q - P‖) * ‖P ^ (n - k)‖ := by
                gcongr; exact Matrix.frobenius_norm_mul _ _
            _ ≤ (Real.sqrt d * ‖Q - P‖) * Real.sqrt d := by gcongr
            _ = d * ‖Q - P‖ := by
                rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)]
      _ = ((n + 1 : ℕ) : ℝ) * d * ‖Q - P‖ := by simp; ring

lemma bound2 {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A ∈ Matrix.rowStochastic ℝ (Fin d))
    (hB : B ∈ Matrix.rowStochastic ℝ (Fin d)) : ‖A - B‖ ≤ 2 * Real.sqrt d := by
  have h : ‖A - B‖ ^ 2 ≤ (2 * Real.sqrt d) ^ 2 := by
    rw [sq_norm_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hle : ∀ i j, (A - B) i j ^ 2 ≤ A i j + B i j := by
      intro i j
      have a0 : 0 ≤ A i j := Matrix.nonneg_of_mem_rowStochastic hA
      have b0 : 0 ≤ B i j := Matrix.nonneg_of_mem_rowStochastic hB
      have a1 := entry_le_one hA i j
      have b1 := entry_le_one hB i j
      rw [Matrix.sub_apply]
      nlinarith
    calc ∑ i, ∑ j, (A - B) i j ^ 2 ≤ ∑ i, ∑ j, (A i j + B i j) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hle i j))
      _ = ∑ i : Fin d, (2 : ℝ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_add_distrib, Matrix.sum_row_of_mem_rowStochastic hA i,
            Matrix.sum_row_of_mem_rowStochastic hB i]
          norm_num
      _ = 2 * d := by simp; ring
      _ ≤ 2 ^ 2 * d := by nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  nlinarith [norm_nonneg (A - B), Real.sqrt_nonneg (d : ℝ)]

theorem solved : ∀ (d n : ℕ) (P Δ : Matrix (Fin d) (Fin d) ℝ),
    P ∈ Matrix.rowStochastic ℝ (Fin d) →
    P + Δ ∈ Matrix.rowStochastic ℝ (Fin d) →
    ‖(P + Δ)^n - P^n‖ ≤ min ((n : ℝ) * d * ‖Δ‖) (2 * Real.sqrt d) := by
  intro d n P Δ hP hQ
  apply le_min
  · have h := bound1 P (P + Δ) hP hQ n
    rwa [add_sub_cancel_left] at h
  · exact bound2 _ _ (pow_mem hQ n) (pow_mem hP n)

end OMA.MO302997P

theorem OMA.solution : type_of% @OMA.S_mo_302997.main := OMA.MO302997P.solved
