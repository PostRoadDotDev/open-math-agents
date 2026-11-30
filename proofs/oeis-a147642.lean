import OMAStatements.S_oeis_a147642
import Mathlib

namespace OMA.A147642P

open OMA.S_oeis_a147642

/-! ## Facts about the radical -/

theorem rad_one : rad 1 = 1 := by simp [rad]

theorem rad_prime {p : ℕ} (hp : p.Prime) : rad p = p := by
  simp [rad, hp.primeFactors]

theorem rad_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : rad (p ^ k) = p := by
  simp [rad, Nat.primeFactors_prime_pow hk hp]

theorem rad_mul {a b : ℕ} (h : Nat.Coprime a b) : rad (a * b) = rad a * rad b := by
  unfold rad
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]

theorem rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-! ## A computable radical by trial division -/

/-- Divide out the factor `d` as long as possible (fuel `f`). -/
def divOut (d f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => n)
    (fun _ ih n => bif Nat.beq (n % d) 0 then ih (n / d) else n) f

theorem divOut_succ (d f n : ℕ) :
    divOut d (f + 1) n = bif Nat.beq (n % d) 0 then divOut d f (n / d) else n := rfl

theorem divOut_spec (d : ℕ) (hd : 2 ≤ d) : ∀ f n, 0 < n → n < d ^ f →
    0 < divOut d f n ∧ (∃ j, n = d ^ j * divOut d f n) ∧ ¬ d ∣ divOut d f n := by
  intro f
  induction f with
  | zero => intro n hn hlt; simp at hlt; omega
  | succ f ih =>
    intro n hn hlt
    rw [divOut_succ]
    cases h : Nat.beq (n % d) 0
    · have h' : n % d ≠ 0 := Nat.ne_of_beq_eq_false h
      simp only [cond_false]
      exact ⟨hn, ⟨0, by simp⟩, fun hdvd => h' (Nat.mod_eq_zero_of_dvd hdvd)⟩
    · have h' : n % d = 0 := Nat.eq_of_beq_eq_true h
      simp only [cond_true]
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h'
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hlt' : n / d < d ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rwa [pow_succ] at hlt
      obtain ⟨h1, ⟨j, hj⟩, h3⟩ := ih (n / d) hpos hlt'
      refine ⟨h1, ⟨j + 1, ?_⟩, h3⟩
      calc n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
        _ = d * (d ^ j * divOut d f (n / d)) := by rw [← hj]
        _ = d ^ (j + 1) * divOut d f (n / d) := by ring

/-- Trial division by odd `d, d + 2, ...`, multiplying the primes found into `acc`. -/
def radLoop (f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun n _ acc => acc * n)
    (fun _ ih n d acc =>
      bif Nat.blt n (d * d) then acc * n
      else bif Nat.beq (n % d) 0 then ih (divOut d 40 (n / d)) (d + 2) (acc * d)
      else ih n (d + 2) acc) f

theorem radLoop_zero (n d acc : ℕ) : radLoop 0 n d acc = acc * n := rfl

theorem radLoop_succ (f n d acc : ℕ) : radLoop (f + 1) n d acc =
    (bif Nat.blt n (d * d) then acc * n
      else bif Nat.beq (n % d) 0 then radLoop f (divOut d 40 (n / d)) (d + 2) (acc * d)
      else radLoop f n (d + 2) acc) := rfl

theorem rad_of_small (n d : ℕ) (hn : 0 < n) (hp : ∀ p, p.Prime → p ∣ n → d ≤ p)
    (hlt : n < d * d) : rad n = n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    subst h1
    exact rad_one
  · by_cases hpr : n.Prime
    · exact rad_prime hpr
    · exfalso
      have h1 := Nat.minFac_sq_le_self hn hpr
      have h2 := hp (Nat.minFac n) (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
      have h3 : d * d ≤ Nat.minFac n * Nat.minFac n := Nat.mul_le_mul h2 h2
      rw [sq] at h1
      exact absurd hlt (not_lt.mpr (le_trans h3 h1))

theorem not_succ_of_odd {p d : ℕ} (hp : p.Prime) (hd : 3 ≤ d) (hodd : d % 2 = 1) :
    p ≠ d + 1 := by
  intro h
  have h2 : 2 ∣ p := by rw [h]; omega
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h3 | h3 <;> omega

theorem big_bound (d : ℕ) (hd : 3 ≤ d) : (1000000000000 : ℕ) < d ^ 40 :=
  lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hd 40)

theorem radLoop_spec : ∀ f n d acc, 0 < n → 3 ≤ d → d % 2 = 1 →
    (∀ p, p.Prime → p ∣ n → d ≤ p) → n < (d + 2 * f) * (d + 2 * f) →
    n < 1000000000000 → radLoop f n d acc = acc * rad n := by
  intro f
  induction f with
  | zero =>
    intro n d acc hn _ _ hp hlt _
    rw [radLoop_zero, rad_of_small n d hn hp (by simpa using hlt)]
  | succ f ih =>
    intro n d acc hn hd hodd hp hlt hbig
    have hfe : d + 2 + 2 * f = d + 2 * (f + 1) := by ring
    rw [radLoop_succ]
    cases hb : Nat.blt n (d * d)
    · simp only [cond_false]
      cases hm : Nat.beq (n % d) 0
      · simp only [cond_false]
        have hnd : ¬ d ∣ n := fun hdvd => Nat.ne_of_beq_eq_false hm (Nat.mod_eq_zero_of_dvd hdvd)
        refine ih n (d + 2) acc hn (by omega) (by omega) ?_ (by rw [hfe]; exact hlt) hbig
        intro p hpp hpn
        have h1 := hp p hpp hpn
        have h2 : p ≠ d := fun h => hnd (h ▸ hpn)
        have h3 := not_succ_of_odd hpp hd hodd
        omega
      · simp only [cond_true]
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm)
        have hdp : d.Prime := by
          have hmf := Nat.minFac_prime (show d ≠ 1 by omega)
          have h1 := hp _ hmf (dvd_trans (Nat.minFac_dvd d) hdvd)
          have h2 := Nat.minFac_le (show 0 < d by omega)
          have h3 : Nat.minFac d = d := le_antisymm h2 h1
          rw [← h3]
          exact hmf
        have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
        have hnd_lt : n / d < d ^ 40 :=
          lt_of_le_of_lt (Nat.div_le_self n d) (lt_trans hbig (big_bound d hd))
        obtain ⟨hrpos, ⟨j, hj⟩, hrd⟩ := divOut_spec d (by omega) 40 (n / d) hnd_pos hnd_lt
        have hn_eq : n = d ^ (j + 1) * divOut d 40 (n / d) := by
          calc n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
            _ = d * (d ^ j * divOut d 40 (n / d)) := by rw [← hj]
            _ = d ^ (j + 1) * divOut d 40 (n / d) := by ring
        have hcop : Nat.Coprime (d ^ (j + 1)) (divOut d 40 (n / d)) :=
          Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hdp).mpr hrd)
        have hrad : rad n = d * rad (divOut d 40 (n / d)) := by
          rw [hn_eq, rad_mul hcop, rad_prime_pow hdp (by omega)]
          rw [← hn_eq]
        have hr_le : divOut d 40 (n / d) ≤ n := by
          conv_rhs => rw [hn_eq]
          exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
        rw [ih (divOut d 40 (n / d)) (d + 2) (acc * d) hrpos (by omega) (by omega) ?_ ?_
          (lt_of_le_of_lt hr_le hbig), hrad]
        · ring
        · intro p hpp hpr
          have hpn : p ∣ n := by
            rw [hn_eq]
            exact dvd_mul_of_dvd_right hpr _
          have h1 := hp p hpp hpn
          have h2 : p ≠ d := fun h => hrd (h ▸ hpr)
          have h3 := not_succ_of_odd hpp hd hodd
          omega
        · rw [hfe]
          exact lt_of_le_of_lt hr_le hlt
    · simp only [cond_true]
      have hlt2 : n < d * d := Nat.le_of_ble_eq_true hb
      rw [rad_of_small n d hn hp hlt2]

/-- The radical, computed by trial division with fuel `F`. -/
def radC (F n : ℕ) : ℕ :=
  bif Nat.beq (n % 2) 0 then radLoop F (divOut 2 40 (n / 2)) 3 2
  else radLoop F n 3 1

theorem radC_spec (F n : ℕ) (hn : 0 < n) (hlt : n < (3 + 2 * F) * (3 + 2 * F))
    (hbig : n < 1000000000000) : radC F n = rad n := by
  unfold radC
  cases hm : Nat.beq (n % 2) 0
  · simp only [cond_false]
    have hodd : ¬ 2 ∣ n := fun h => Nat.ne_of_beq_eq_false hm (Nat.mod_eq_zero_of_dvd h)
    rw [radLoop_spec F n 3 1 hn le_rfl rfl ?_ hlt hbig, one_mul]
    intro p hpp hpn
    have h2 := hpp.two_le
    have h3 : p ≠ 2 := fun h => hodd (h ▸ hpn)
    omega
  · simp only [cond_true]
    have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm)
    have hpos : 0 < n / 2 := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by norm_num)
    have h2pow : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
    obtain ⟨hrpos, ⟨j, hj⟩, hrd⟩ :=
      divOut_spec 2 le_rfl 40 (n / 2) hpos (by rw [h2pow]; omega)
    have hn_eq : n = 2 ^ (j + 1) * divOut 2 40 (n / 2) := by
      calc n = 2 * (n / 2) := (Nat.mul_div_cancel' hdvd).symm
        _ = 2 * (2 ^ j * divOut 2 40 (n / 2)) := by rw [← hj]
        _ = 2 ^ (j + 1) * divOut 2 40 (n / 2) := by ring
    have hcop : Nat.Coprime (2 ^ (j + 1)) (divOut 2 40 (n / 2)) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hrd)
    have hrad : rad n = 2 * rad (divOut 2 40 (n / 2)) := by
      rw [hn_eq, rad_mul hcop, rad_prime_pow Nat.prime_two (by omega)]
      rw [← hn_eq]
    have hr_le : divOut 2 40 (n / 2) ≤ n := by
      conv_rhs => rw [hn_eq]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
    rw [radLoop_spec F (divOut 2 40 (n / 2)) 3 2 hrpos le_rfl rfl ?_ (lt_of_le_of_lt hr_le hlt)
      (lt_of_le_of_lt hr_le hbig), hrad]
    intro p hpp hpr
    have h2 := hpp.two_le
    have h3 : p ≠ 2 := fun h => hrd (h ▸ hpr)
    omega

/-! ## Exhaustive lower bounds for the radicals of the pairs of `23 ^ y` -/

/-- Check `L ≤ rad A * rad (N - A) * 23` for the coprime `A = 1, ..., k`. -/
def chk (N L F k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j ih =>
      (bif Nat.beq (Nat.gcd (j + 1) (N - (j + 1))) 1 then
        (bif Nat.ble L (radC F (j + 1) * 23) then true
          else Nat.ble L (radC F (j + 1) * radC F (N - (j + 1)) * 23))
       else true) && ih) k

theorem chk_succ (N L F k : ℕ) : chk N L F (k + 1) =
    ((bif Nat.beq (Nat.gcd (k + 1) (N - (k + 1))) 1 then
        (bif Nat.ble L (radC F (k + 1) * 23) then true
          else Nat.ble L (radC F (k + 1) * radC F (N - (k + 1)) * 23))
       else true) && chk N L F k) := rfl

theorem chk_spec (N L : ℕ) (hN : N < 363609) : ∀ k, chk N L 300 k = true →
    ∀ A, 0 < A → A ≤ k → A < N → Nat.Coprime A (N - A) → L ≤ rad A * rad (N - A) * 23 := by
  intro k
  induction k with
  | zero => intro _ A hA hAk; omega
  | succ k ih =>
    intro hc A hA hAk hAN hcop
    rw [chk_succ, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    rcases Nat.lt_or_ge A (k + 1) with hlt | hge
    · exact ih h2 A hA (by omega) hAN hcop
    · have hAeq : A = k + 1 := by omega
      subst hAeq
      have hg : Nat.beq (Nat.gcd (k + 1) (N - (k + 1))) 1 = true := by
        have hc1 : Nat.gcd (k + 1) (N - (k + 1)) = 1 := hcop
        rw [hc1]
        rfl
      rw [hg, cond_true] at h1
      have hF : (3 + 2 * 300) * (3 + 2 * 300) = 363609 := by norm_num
      have hra : radC 300 (k + 1) = rad (k + 1) :=
        radC_spec 300 (k + 1) hA (by rw [hF]; omega) (by omega)
      have hrb : radC 300 (N - (k + 1)) = rad (N - (k + 1)) :=
        radC_spec 300 _ (by omega) (by rw [hF]; omega) (by omega)
      rw [hra, hrb] at h1
      cases hb : Nat.ble L (rad (k + 1) * 23)
      · rw [hb, cond_false] at h1
        exact Nat.le_of_ble_eq_true h1
      · have h3 := Nat.le_of_ble_eq_true hb
        have hpos := rad_pos (N - (k + 1))
        calc L ≤ rad (k + 1) * 23 := h3
          _ = rad (k + 1) * 1 * 23 := by ring
          _ ≤ rad (k + 1) * rad (N - (k + 1)) * 23 := by gcongr; omega

theorem bound_all (N L : ℕ) (hN : N < 363609) (hodd : N % 2 = 1)
    (hc : chk N L 300 ((N - 1) / 2) = true) :
    ∀ A, 0 < A → A < N → Nat.Coprime A (N - A) → L ≤ rad A * rad (N - A) * 23 := by
  intro A hA hAN hcop
  rcases le_or_gt A ((N - 1) / 2) with h | h
  · exact chk_spec N L hN _ hc A hA h hAN hcop
  · have hNA : N - (N - A) = A := by omega
    have hB := chk_spec N L hN _ hc (N - A) (by omega) (by omega) (by omega)
      (by rw [hNA]; exact hcop.symm)
    rw [hNA] at hB
    calc L ≤ rad (N - A) * rad A * 23 := hB
      _ = rad A * rad (N - A) * 23 := by ring

theorem pair_bound {N L A B : ℕ}
    (hall : ∀ A, 0 < A → A < N → Nat.Coprime A (N - A) → L ≤ rad A * rad (N - A) * 23)
    (h : IsPair A B N) : L ≤ rad A * rad B * 23 := by
  obtain ⟨hA, hB, hsum, hcop⟩ := h
  have hBeq : B = N - A := by omega
  subst hBeq
  exact hall A hA (by omega) hcop

theorem N1 : ∀ A, 0 < A → A < 23 ^ 1 → Nat.Coprime A (23 ^ 1 - A) →
    322 ≤ rad A * rad (23 ^ 1 - A) * 23 :=
  bound_all (23 ^ 1) 322 (by norm_num) (by norm_num) (by decide +kernel)

theorem N2 : ∀ A, 0 < A → A < 23 ^ 2 → Nat.Coprime A (23 ^ 2 - A) →
    782 ≤ rad A * rad (23 ^ 2 - A) * 23 :=
  bound_all (23 ^ 2) 782 (by norm_num) (by norm_num) (by decide +kernel)

theorem N3 : ∀ A, 0 < A → A < 23 ^ 3 → Nat.Coprime A (23 ^ 3 - A) →
    4830 ≤ rad A * rad (23 ^ 3 - A) * 23 :=
  bound_all (23 ^ 3) 4830 (by norm_num) (by norm_num) (by decide +kernel)

/-- Check `L ≤ rad A * rad (N - A) * 23` for the coprime `A = s + 1, ..., s + k`. -/
def chkR (N L F s k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j ih =>
      (bif Nat.beq (Nat.gcd (s + j + 1) (N - (s + j + 1))) 1 then
        (bif Nat.ble L (radC F (s + j + 1) * 23) then true
          else Nat.ble L (radC F (s + j + 1) * radC F (N - (s + j + 1)) * 23))
       else true) && ih) k

theorem chkR_succ (N L F s k : ℕ) : chkR N L F s (k + 1) =
    ((bif Nat.beq (Nat.gcd (s + k + 1) (N - (s + k + 1))) 1 then
        (bif Nat.ble L (radC F (s + k + 1) * 23) then true
          else Nat.ble L (radC F (s + k + 1) * radC F (N - (s + k + 1)) * 23))
       else true) && chkR N L F s k) := rfl

theorem chkR_spec (N L s : ℕ) (hN : N < 363609) : ∀ k, chkR N L 300 s k = true →
    ∀ A, s < A → A ≤ s + k → A < N → Nat.Coprime A (N - A) → L ≤ rad A * rad (N - A) * 23 := by
  intro k
  induction k with
  | zero => intro _ A hA hAk; omega
  | succ k ih =>
    intro hc A hA hAk hAN hcop
    rw [chkR_succ, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    rcases Nat.lt_or_ge A (s + k + 1) with hlt | hge
    · exact ih h2 A hA (by omega) hAN hcop
    · have hAeq : A = s + k + 1 := by omega
      subst hAeq
      have hg : Nat.beq (Nat.gcd (s + k + 1) (N - (s + k + 1))) 1 = true := by
        have hc1 : Nat.gcd (s + k + 1) (N - (s + k + 1)) = 1 := hcop
        rw [hc1]
        rfl
      rw [hg, cond_true] at h1
      have hF : (3 + 2 * 300) * (3 + 2 * 300) = 363609 := by norm_num
      have hra : radC 300 (s + k + 1) = rad (s + k + 1) :=
        radC_spec 300 (s + k + 1) (by omega) (by rw [hF]; omega) (by omega)
      have hrb : radC 300 (N - (s + k + 1)) = rad (N - (s + k + 1)) :=
        radC_spec 300 _ (by omega) (by rw [hF]; omega) (by omega)
      rw [hra, hrb] at h1
      cases hb : Nat.ble L (rad (s + k + 1) * 23)
      · rw [hb, cond_false] at h1
        exact Nat.le_of_ble_eq_true h1
      · have h3 := Nat.le_of_ble_eq_true hb
        have hpos := rad_pos (N - (s + k + 1))
        calc L ≤ rad (s + k + 1) * 23 := h3
          _ = rad (s + k + 1) * 1 * 23 := by ring
          _ ≤ rad (s + k + 1) * rad (N - (s + k + 1)) * 23 := by gcongr; omega

theorem chunks (N L size : ℕ) (hN : N < 363609) : ∀ c,
    (∀ i, i < c → chkR N L 300 (i * size) size = true) →
    ∀ A, 0 < A → A ≤ c * size → A < N → Nat.Coprime A (N - A) →
      L ≤ rad A * rad (N - A) * 23 := by
  intro c
  induction c with
  | zero => intro _ A hA h; simp at h; omega
  | succ c ih =>
    intro hc A hA hAc hAN hcop
    have hmul : (c + 1) * size = c * size + size := by ring
    rw [hmul] at hAc
    generalize ht : c * size = t at hAc
    rcases Nat.lt_or_ge t A with h | h
    · have hcc := hc c (by omega)
      rw [ht] at hcc
      exact chkR_spec N L t hN size hcc A h hAc hAN hcop
    · exact ih (fun i hi => hc i (by omega)) A hA (by omega) hAN hcop

set_option maxHeartbeats 0 in
theorem c4_0 : chkR (23 ^ 4) 82110 300 (0 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_1 : chkR (23 ^ 4) 82110 300 (1 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_2 : chkR (23 ^ 4) 82110 300 (2 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_3 : chkR (23 ^ 4) 82110 300 (3 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_4 : chkR (23 ^ 4) 82110 300 (4 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_5 : chkR (23 ^ 4) 82110 300 (5 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_6 : chkR (23 ^ 4) 82110 300 (6 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_7 : chkR (23 ^ 4) 82110 300 (7 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_8 : chkR (23 ^ 4) 82110 300 (8 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_9 : chkR (23 ^ 4) 82110 300 (9 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_10 : chkR (23 ^ 4) 82110 300 (10 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_11 : chkR (23 ^ 4) 82110 300 (11 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_12 : chkR (23 ^ 4) 82110 300 (12 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_13 : chkR (23 ^ 4) 82110 300 (13 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_14 : chkR (23 ^ 4) 82110 300 (14 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_15 : chkR (23 ^ 4) 82110 300 (15 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_16 : chkR (23 ^ 4) 82110 300 (16 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_17 : chkR (23 ^ 4) 82110 300 (17 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_18 : chkR (23 ^ 4) 82110 300 (18 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_19 : chkR (23 ^ 4) 82110 300 (19 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_20 : chkR (23 ^ 4) 82110 300 (20 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_21 : chkR (23 ^ 4) 82110 300 (21 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_22 : chkR (23 ^ 4) 82110 300 (22 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_23 : chkR (23 ^ 4) 82110 300 (23 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_24 : chkR (23 ^ 4) 82110 300 (24 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_25 : chkR (23 ^ 4) 82110 300 (25 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_26 : chkR (23 ^ 4) 82110 300 (26 * 5000) 5000 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4_27 : chkR (23 ^ 4) 82110 300 (27 * 5000) 5000 = true := by
  decide +kernel

theorem N4half : ∀ A, 0 < A → A ≤ 28 * 5000 → A < 23 ^ 4 → Nat.Coprime A (23 ^ 4 - A) →
    82110 ≤ rad A * rad (23 ^ 4 - A) * 23 :=
  chunks (23 ^ 4) 82110 5000 (by norm_num) 28 (by
    intro i hi
    interval_cases i
    exacts [c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10, c4_11, c4_12, c4_13, c4_14, c4_15, c4_16, c4_17, c4_18, c4_19, c4_20, c4_21, c4_22, c4_23, c4_24, c4_25, c4_26, c4_27])

theorem N4 : ∀ A, 0 < A → A < 23 ^ 4 → Nat.Coprime A (23 ^ 4 - A) →
    82110 ≤ rad A * rad (23 ^ 4 - A) * 23 := by
  intro A hA hAN hcop
  have hN : (23 : ℕ) ^ 4 = 279841 := by norm_num
  rcases le_or_gt A 139920 with h | h
  · exact N4half A hA (by omega) hAN hcop
  · have hNA : 23 ^ 4 - (23 ^ 4 - A) = A := by omega
    have hB := N4half (23 ^ 4 - A) (by omega) (by omega) (by omega)
      (by rw [hNA]; exact hcop.symm)
    rw [hNA] at hB
    calc 82110 ≤ rad (23 ^ 4 - A) * rad A * 23 := hB
      _ = rad A * rad (23 ^ 4 - A) * 23 := by ring

/-! ## The merit of a pair -/

theorem rad_pair {A B y : ℕ} (hy : 1 ≤ y) (h : IsPair A B (23 ^ y)) :
    rad (A * B * (A + B)) = rad A * rad B * 23 := by
  obtain ⟨_, _, hsum, hcop⟩ := h
  have hcA : Nat.Coprime A (A + B) := Nat.coprime_self_add_right.mpr hcop
  have hcB : Nat.Coprime B (A + B) := Nat.coprime_add_self_right.mpr hcop.symm
  have hcAB : Nat.Coprime (A * B) (A + B) := Nat.Coprime.mul hcA hcB
  rw [rad_mul hcAB, rad_mul hcop, hsum, rad_prime_pow (by norm_num) (by omega)]

theorem merit_eq {A B y : ℕ} (hy : 1 ≤ y) (h : IsPair A B (23 ^ y)) :
    merit A B = ((y : ℝ) * Real.log 23) / Real.log ((rad A * rad B * 23 : ℕ) : ℝ) := by
  unfold merit
  rw [rad_pair hy h, h.2.2.1]
  push_cast
  rw [Real.log_pow]

theorem big_rad (A B : ℕ) : (1 : ℝ) < ((rad A * rad B * 23 : ℕ) : ℝ) := by
  have h1 := rad_pos A
  have h2 := rad_pos B
  have h3 : 1 < rad A * rad B * 23 := by
    have : 1 ≤ rad A * rad B := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  exact_mod_cast h3

theorem merit_lt_iff {A B x A' B' y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : IsPair A B (23 ^ x)) (h' : IsPair A' B' (23 ^ y)) :
    merit A' B' < merit A B ↔ (rad A * rad B * 23) ^ y < (rad A' * rad B' * 23) ^ x := by
  rw [merit_eq hy h', merit_eq hx h]
  have hR := big_rad A B
  have hR' := big_rad A' B'
  have hL : 0 < Real.log 23 := Real.log_pos (by norm_num)
  have hlR := Real.log_pos hR
  have hlR' := Real.log_pos hR'
  rw [div_lt_div_iff₀ hlR' hlR]
  have key : (y : ℝ) * Real.log 23 * Real.log ((rad A * rad B * 23 : ℕ) : ℝ) <
      (x : ℝ) * Real.log 23 * Real.log ((rad A' * rad B' * 23 : ℕ) : ℝ) ↔
      (y : ℝ) * Real.log ((rad A * rad B * 23 : ℕ) : ℝ) <
      (x : ℝ) * Real.log ((rad A' * rad B' * 23 : ℕ) : ℝ) := by
    constructor
    · intro h1; nlinarith
    · intro h1; nlinarith
  rw [key, ← Real.log_pow, ← Real.log_pow, Real.log_lt_log_iff (by positivity) (by positivity)]
  norm_cast

/-! ## The four records and the missing one -/

theorem rad2 : rad 2 = 2 := rad_prime Nat.prime_two

theorem rad17 : rad 17 = 17 := rad_prime (by norm_num)

theorem rad512 : rad 512 = 2 := by
  rw [show (512 : ℕ) = 2 ^ 9 by norm_num]
  exact rad_prime_pow Nat.prime_two (by norm_num)

theorem rad162 : rad 162 = 6 := by
  rw [show (162 : ℕ) = 2 * 3 ^ 4 by norm_num, rad_mul (by norm_num), rad_prime Nat.prime_two,
    rad_prime_pow Nat.prime_three (by norm_num)]

theorem rad12005 : rad 12005 = 35 := by
  rw [show (12005 : ℕ) = 5 * 7 ^ 4 by norm_num, rad_mul (by norm_num), rad_prime (by norm_num),
    rad_prime_pow (by norm_num) (by norm_num)]

theorem rad6436341 : rad 6436341 = 327 := by
  rw [show (6436341 : ℕ) = 3 ^ 10 * 109 by norm_num, rad_mul (by norm_num),
    rad_prime_pow Nat.prime_three (by norm_num), rad_prime (by norm_num)]

theorem pair1 : IsPair 1 22 (23 ^ 1) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem pair2 : IsPair 17 512 (23 ^ 2) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem pair3 : IsPair 162 12005 (23 ^ 3) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem pair5 : IsPair 2 6436341 (23 ^ 5) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem rec1 : IsRecord 1 := ⟨le_rfl, 1, 22, pair1, fun y hy hyx => absurd hyx (by omega)⟩

theorem rec2 : IsRecord 2 := by
  refine ⟨by norm_num, 17, 512, pair2, ?_⟩
  intro y hy hyx A' B' hP
  have hy1 : y = 1 := by omega
  subst hy1
  rw [merit_lt_iff (by norm_num) le_rfl pair2 hP, rad17, rad512]
  have hb := pair_bound N1 hP
  calc (17 * 2 * 23) ^ 1 < 322 ^ 2 := by norm_num
    _ ≤ (rad A' * rad B' * 23) ^ 2 := Nat.pow_le_pow_left hb 2

theorem rec3 : IsRecord 3 := by
  refine ⟨by norm_num, 162, 12005, pair3, ?_⟩
  intro y hy hyx A' B' hP
  rw [merit_lt_iff (by norm_num) hy pair3 hP, rad162, rad12005]
  interval_cases y
  · have hb := pair_bound N1 hP
    calc (6 * 35 * 23) ^ 1 < 322 ^ 3 := by norm_num
      _ ≤ (rad A' * rad B' * 23) ^ 3 := Nat.pow_le_pow_left hb 3
  · have hb := pair_bound N2 hP
    calc (6 * 35 * 23) ^ 2 < 782 ^ 3 := by norm_num
      _ ≤ (rad A' * rad B' * 23) ^ 3 := Nat.pow_le_pow_left hb 3

theorem rec5 : IsRecord 5 := by
  refine ⟨by norm_num, 2, 6436341, pair5, ?_⟩
  intro y hy hyx A' B' hP
  rw [merit_lt_iff (by norm_num) hy pair5 hP, rad2, rad6436341]
  interval_cases y
  · have hb := pair_bound N1 hP
    calc (2 * 327 * 23) ^ 1 < 322 ^ 5 := by norm_num
      _ ≤ (rad A' * rad B' * 23) ^ 5 := Nat.pow_le_pow_left hb 5
  · have hb := pair_bound N2 hP
    calc (2 * 327 * 23) ^ 2 < 782 ^ 5 := by norm_num
      _ ≤ (rad A' * rad B' * 23) ^ 5 := Nat.pow_le_pow_left hb 5
  · have hb := pair_bound N3 hP
    calc (2 * 327 * 23) ^ 3 < 4830 ^ 5 := by norm_num
      _ ≤ (rad A' * rad B' * 23) ^ 5 := Nat.pow_le_pow_left hb 5
  · have hb := pair_bound N4 hP
    calc (2 * 327 * 23) ^ 4 < 82110 ^ 5 := by norm_num
      _ ≤ (rad A' * rad B' * 23) ^ 5 := Nat.pow_le_pow_left hb 5

theorem not_rec4 : ¬ IsRecord 4 := by
  rintro ⟨_, A, B, hP, hall⟩
  have h := hall 3 (by norm_num) (by norm_num) 162 12005 pair3
  rw [merit_lt_iff (by norm_num) (by norm_num) hP pair3, rad162, rad12005] at h
  have hb := pair_bound N4 hP
  have h3 : 82110 ^ 3 ≤ (rad A * rad B * 23) ^ 3 := Nat.pow_le_pow_left hb 3
  have key : (6 * 35 * 23) ^ 4 ≤ (rad A * rad B * 23) ^ 3 := le_trans (by norm_num) h3
  exact absurd h (not_lt.mpr key)

theorem solved : {C : ℕ | (∃ x : ℕ, IsRecord x ∧ C = 23 ^ x) ∧ C ≤ 6436343} =
    ({23, 529, 12167, 6436343} : Set ℕ) := by
  ext C
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hle⟩
    have hx1 := hx.1
    have hx5 : x ≤ 5 := by
      by_contra h
      push_neg at h
      have h6 : 23 ^ 6 ≤ 23 ^ x := Nat.pow_le_pow_right (by norm_num) h
      exact absurd (le_trans h6 hle) (by norm_num)
    interval_cases x
    · left; norm_num
    · right; left; norm_num
    · right; right; left; norm_num
    · exact absurd hx not_rec4
    · right; right; right; norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨1, rec1, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨2, rec2, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨3, rec3, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, rec5, by norm_num⟩, by norm_num⟩

end OMA.A147642P

theorem OMA.solution : type_of% @OMA.S_oeis_a147642.main := OMA.A147642P.solved
