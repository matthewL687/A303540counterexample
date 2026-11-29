import Mathlib

/-!
# A counterexample to Zhi-Wei Sun's conjecture OEIS A303540

Sun conjectured that every integer n > 1 is a sum of two squares and two
central binomial coefficients: n = a^2 + b^2 + C(2c,c) + C(2d,d).
We show that n = 210107364447 is NOT of this form.

Primes q >= 10^6 are certified with `native_decide` (computing `Nat.minFac q = q`);
all smaller primes and all other steps are checked by the kernel.

Method: c, d <= 20 (C(42,21) > n). For each of the 21*21 pairs (c,d), either the
offset exceeds n, or m = n - C(2c,c) - C(2d,d) has a prime q = 3 (mod 4) to an
odd power, so m is not a sum of two squares (proved below by Fermat-style descent).
-/

set_option maxHeartbeats 0

namespace A303540

/-- If a prime `q = 3 mod 4` divides `x^2 + y^2`, then `q` divides `x`
(otherwise `(y/x)^2 = -1` in `ZMod q`, but `-1` is not a square mod `q`). -/
theorem key_dvd {q x y : ℕ} (hq : q.Prime) (h4 : q % 4 = 3) (h : q ∣ x ^ 2 + y ^ 2) : q ∣ x := by
  have hfact : Fact q.Prime := ⟨hq⟩
  by_contra hx
  have hx' : (x : ZMod q) ≠ 0 := fun h0 => hx ((CharP.cast_eq_zero_iff (ZMod q) q x).mp h0)
  have h0 : (x : ZMod q) ^ 2 + (y : ZMod q) ^ 2 = 0 := by
    have h1 := (CharP.cast_eq_zero_iff (ZMod q) q (x ^ 2 + y ^ 2)).mpr h
    push_cast at h1
    exact h1
  have hinv : (x : ZMod q) * (x : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hx'
  have hsq : IsSquare (-1 : ZMod q) := ⟨(y : ZMod q) * (x : ZMod q)⁻¹, by
    linear_combination (-((x : ZMod q)⁻¹) ^ 2) * h0 + ((x : ZMod q) * (x : ZMod q)⁻¹ + 1) * hinv⟩
  first
  | exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h4
  | exact ((ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq) h4
  | exact absurd h4 (Nat.Prime.mod_four_ne_three_of_dvd_isSquare_neg_one hq (dvd_refl q) hsq)

/-- Descent: if `q = 3 mod 4` is prime and `q ∤ k`, then `q^(2j+1) * k` is never `x^2 + y^2`. -/
theorem no_rep {q k : ℕ} (hq : q.Prime) (h4 : q % 4 = 3) (hk : ¬ q ∣ k) :
    ∀ j x y : ℕ, q ^ (2 * j + 1) * k ≠ x ^ 2 + y ^ 2 := by
  intro j
  induction j with
  | zero =>
    intro x y h
    have hd : q ∣ x ^ 2 + y ^ 2 := ⟨k, by rw [← h]; ring⟩
    have hd' : q ∣ y ^ 2 + x ^ 2 := by rwa [add_comm] at hd
    obtain ⟨x', rfl⟩ := key_dvd hq h4 hd
    obtain ⟨y', rfl⟩ := key_dvd hq h4 hd'
    have h' : q * k = q * (q * (x' ^ 2 + y' ^ 2)) := by
      rw [show q * k = q ^ (2 * 0 + 1) * k by ring, h]
      ring
    exact hk ⟨_, Nat.eq_of_mul_eq_mul_left hq.pos h'⟩
  | succ j ih =>
    intro x y h
    have hd : q ∣ x ^ 2 + y ^ 2 := ⟨q ^ (2 * j + 2) * k, by rw [← h]; ring⟩
    have hd' : q ∣ y ^ 2 + x ^ 2 := by rwa [add_comm] at hd
    obtain ⟨x', rfl⟩ := key_dvd hq h4 hd
    obtain ⟨y', rfl⟩ := key_dvd hq h4 hd'
    apply ih x' y'
    have h' : q ^ 2 * (q ^ (2 * j + 1) * k) = q ^ 2 * (x' ^ 2 + y' ^ 2) := by
      rw [show q ^ 2 * (q ^ (2 * j + 1) * k) = q ^ (2 * (j + 1) + 1) * k by ring, h]
      ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) h'

/-- If a prime `q = 3 mod 4` divides `m` exactly to an odd power, `m` is not a sum of two squares. -/
theorem not_sum_two_sq {m q e k : ℕ} (hq : q.Prime) (h4 : q % 4 = 3) (he : Odd e)
    (hm : m = q ^ e * k) (hk : ¬ q ∣ k) : ¬ ∃ x y : ℕ, m = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, hxy⟩
  obtain ⟨j, rfl⟩ := he
  exact no_rep hq h4 hk j x y (hm.symm.trans hxy)

/-- One step of the recurrence `(n+1) * C(2n+2,n+1) = 2(2n+1) * C(2n,n)`. -/
theorem cb_succ_val (n v w : ℕ) (hv : Nat.centralBinom n = v)
    (h : (n + 1) * w = 2 * (2 * n + 1) * v) : Nat.centralBinom (n + 1) = w := by
  have h' := Nat.succ_mul_centralBinom_succ n
  rw [hv, ← h] at h'
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h'

theorem cb_le_succ (n : ℕ) : Nat.centralBinom n ≤ Nat.centralBinom (n + 1) := by
  have h := Nat.succ_mul_centralBinom_succ n
  have h2 : (n + 1) * Nat.centralBinom n ≤ (n + 1) * Nat.centralBinom (n + 1) := by
    rw [h]
    exact Nat.mul_le_mul (by omega) le_rfl
  exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos n)

theorem cb_mono : Monotone Nat.centralBinom := monotone_nat_of_le_succ cb_le_succ

theorem cb0 : Nat.centralBinom 0 = 1 := Nat.centralBinom_zero
theorem cb1 : Nat.centralBinom 1 = 2 := cb_succ_val 0 _ _ cb0 (by norm_num)
theorem cb2 : Nat.centralBinom 2 = 6 := cb_succ_val 1 _ _ cb1 (by norm_num)
theorem cb3 : Nat.centralBinom 3 = 20 := cb_succ_val 2 _ _ cb2 (by norm_num)
theorem cb4 : Nat.centralBinom 4 = 70 := cb_succ_val 3 _ _ cb3 (by norm_num)
theorem cb5 : Nat.centralBinom 5 = 252 := cb_succ_val 4 _ _ cb4 (by norm_num)
theorem cb6 : Nat.centralBinom 6 = 924 := cb_succ_val 5 _ _ cb5 (by norm_num)
theorem cb7 : Nat.centralBinom 7 = 3432 := cb_succ_val 6 _ _ cb6 (by norm_num)
theorem cb8 : Nat.centralBinom 8 = 12870 := cb_succ_val 7 _ _ cb7 (by norm_num)
theorem cb9 : Nat.centralBinom 9 = 48620 := cb_succ_val 8 _ _ cb8 (by norm_num)
theorem cb10 : Nat.centralBinom 10 = 184756 := cb_succ_val 9 _ _ cb9 (by norm_num)
theorem cb11 : Nat.centralBinom 11 = 705432 := cb_succ_val 10 _ _ cb10 (by norm_num)
theorem cb12 : Nat.centralBinom 12 = 2704156 := cb_succ_val 11 _ _ cb11 (by norm_num)
theorem cb13 : Nat.centralBinom 13 = 10400600 := cb_succ_val 12 _ _ cb12 (by norm_num)
theorem cb14 : Nat.centralBinom 14 = 40116600 := cb_succ_val 13 _ _ cb13 (by norm_num)
theorem cb15 : Nat.centralBinom 15 = 155117520 := cb_succ_val 14 _ _ cb14 (by norm_num)
theorem cb16 : Nat.centralBinom 16 = 601080390 := cb_succ_val 15 _ _ cb15 (by norm_num)
theorem cb17 : Nat.centralBinom 17 = 2333606220 := cb_succ_val 16 _ _ cb16 (by norm_num)
theorem cb18 : Nat.centralBinom 18 = 9075135300 := cb_succ_val 17 _ _ cb17 (by norm_num)
theorem cb19 : Nat.centralBinom 19 = 35345263800 := cb_succ_val 18 _ _ cb18 (by norm_num)
theorem cb20 : Nat.centralBinom 20 = 137846528820 := cb_succ_val 19 _ _ cb19 (by norm_num)
theorem cb21 : Nat.centralBinom 21 = 538257874440 := cb_succ_val 20 _ _ cb20 (by norm_num)

theorem case_0_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 0) : False := by
  simp only [cb0] at h
  exact not_sum_two_sq (m := 210107364445) (q := 11) (e := 1) (k := 19100669495)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 1) : False := by
  simp only [cb0, cb1] at h
  exact not_sum_two_sq (m := 210107364444) (q := 4219) (e := 1) (k := 49800276)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 2) : False := by
  simp only [cb0, cb2] at h
  exact not_sum_two_sq (m := 210107364440) (q := 5252684111) (e := 1) (k := 40)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 3) : False := by
  simp only [cb0, cb3] at h
  exact not_sum_two_sq (m := 210107364426) (q := 3) (e := 3) (k := 7781754238)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 4) : False := by
  simp only [cb0, cb4] at h
  exact not_sum_two_sq (m := 210107364376) (q := 7) (e := 1) (k := 30015337768)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 5) : False := by
  simp only [cb0, cb5] at h
  exact not_sum_two_sq (m := 210107364194) (q := 7) (e := 1) (k := 30015337742)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 6) : False := by
  simp only [cb0, cb6] at h
  exact not_sum_two_sq (m := 210107363522) (q := 1831) (e := 1) (k := 114750062)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 7) : False := by
  simp only [cb0, cb7] at h
  exact not_sum_two_sq (m := 210107361014) (q := 43) (e := 1) (k := 4886217698)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 8) : False := by
  simp only [cb0, cb8] at h
  exact not_sum_two_sq (m := 210107351576) (q := 26263418947) (e := 1) (k := 8)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 9) : False := by
  simp only [cb0, cb9] at h
  exact not_sum_two_sq (m := 210107315826) (q := 3) (e := 3) (k := 7781752438)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 10) : False := by
  simp only [cb0, cb10] at h
  exact not_sum_two_sq (m := 210107179690) (q := 191) (e := 1) (k := 1100037590)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 11) : False := by
  simp only [cb0, cb11] at h
  exact not_sum_two_sq (m := 210106659014) (q := 7) (e := 1) (k := 30015237002)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 12) : False := by
  simp only [cb0, cb12] at h
  exact not_sum_two_sq (m := 210104660290) (q := 7) (e := 3) (k := 612550030)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 13) : False := by
  simp only [cb0, cb13] at h
  exact not_sum_two_sq (m := 210096963846) (q := 7) (e := 1) (k := 30013851978)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 14) : False := by
  simp only [cb0, cb14] at h
  exact not_sum_two_sq (m := 210067247846) (q := 23) (e := 1) (k := 9133358602)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 15) : False := by
  simp only [cb0, cb15] at h
  exact not_sum_two_sq (m := 209952246926) (q := 23) (e := 1) (k := 9128358562)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 16) : False := by
  simp only [cb0, cb16] at h
  exact not_sum_two_sq (m := 209506284056) (q := 23) (e := 1) (k := 9108968872)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 17) : False := by
  simp only [cb0, cb17] at h
  exact not_sum_two_sq (m := 207773758226) (q := 23) (e := 1) (k := 9033641662)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 18) : False := by
  simp only [cb0, cb18] at h
  exact not_sum_two_sq (m := 201032229146) (q := 23) (e := 1) (k := 8740531702)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 19) : False := by
  simp only [cb0, cb19] at h
  exact not_sum_two_sq (m := 174762100646) (q := 7) (e := 1) (k := 24966014378)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_0_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 0 + Nat.centralBinom 20) : False := by
  simp only [cb0, cb20] at h
  exact not_sum_two_sq (m := 72260835626) (q := 7) (e := 1) (k := 10322976518)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 0) : False := by
  simp only [cb1, cb0] at h
  exact not_sum_two_sq (m := 210107364444) (q := 4219) (e := 1) (k := 49800276)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 1) : False := by
  simp only [cb1] at h
  exact not_sum_two_sq (m := 210107364443) (q := 6367) (e := 1) (k := 32999429)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 2) : False := by
  simp only [cb1, cb2] at h
  exact not_sum_two_sq (m := 210107364439) (q := 7) (e := 1) (k := 30015337777)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 3) : False := by
  simp only [cb1, cb3] at h
  exact not_sum_two_sq (m := 210107364425) (q := 7) (e := 1) (k := 30015337775)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 4) : False := by
  simp only [cb1, cb4] at h
  exact not_sum_two_sq (m := 210107364375) (q := 3) (e := 1) (k := 70035788125)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 5) : False := by
  simp only [cb1, cb5] at h
  exact not_sum_two_sq (m := 210107364193) (q := 23) (e := 1) (k := 9135102791)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 6) : False := by
  simp only [cb1, cb6] at h
  exact not_sum_two_sq (m := 210107363521) (q := 11) (e := 1) (k := 19100669411)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 7) : False := by
  simp only [cb1, cb7] at h
  exact not_sum_two_sq (m := 210107361013) (q := 11) (e := 1) (k := 19100669183)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 8) : False := by
  simp only [cb1, cb8] at h
  exact not_sum_two_sq (m := 210107351575) (q := 11) (e := 1) (k := 19100668325)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 9) : False := by
  simp only [cb1, cb9] at h
  exact not_sum_two_sq (m := 210107315825) (q := 11) (e := 1) (k := 19100665075)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 10) : False := by
  simp only [cb1, cb10] at h
  exact not_sum_two_sq (m := 210107179689) (q := 3) (e := 1) (k := 70035726563)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 11) : False := by
  simp only [cb1, cb11] at h
  exact not_sum_two_sq (m := 210106659013) (q := 23) (e := 1) (k := 9135072131)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 12) : False := by
  simp only [cb1, cb12] at h
  exact not_sum_two_sq (m := 210104660289) (q := 3) (e := 1) (k := 70034886763)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 13) : False := by
  simp only [cb1, cb13] at h
  exact not_sum_two_sq (m := 210096963845) (q := 179) (e := 1) (k := 1173726055)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 14) : False := by
  simp only [cb1, cb14] at h
  exact not_sum_two_sq (m := 210067247845) (q := 7) (e := 1) (k := 30009606835)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 15) : False := by
  simp only [cb1, cb15] at h
  exact not_sum_two_sq (m := 209952246925) (q := 24223) (e := 1) (k := 8667475)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 16) : False := by
  simp only [cb1, cb16] at h
  exact not_sum_two_sq (m := 209506284055) (q := 5231) (e := 1) (k := 40050905)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 17) : False := by
  simp only [cb1, cb17] at h
  exact not_sum_two_sq (m := 207773758225) (q := 11) (e := 1) (k := 18888523475)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 18) : False := by
  simp only [cb1, cb18] at h
  exact not_sum_two_sq (m := 201032229145) (q := 11) (e := 1) (k := 18275657195)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 19) : False := by
  simp only [cb1, cb19] at h
  exact not_sum_two_sq (m := 174762100645) (q := 11) (e := 1) (k := 15887463695)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_1_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 1 + Nat.centralBinom 20) : False := by
  simp only [cb1, cb20] at h
  exact not_sum_two_sq (m := 72260835625) (q := 11) (e := 1) (k := 6569166875)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 0) : False := by
  simp only [cb2, cb0] at h
  exact not_sum_two_sq (m := 210107364440) (q := 5252684111) (e := 1) (k := 40)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 1) : False := by
  simp only [cb2, cb1] at h
  exact not_sum_two_sq (m := 210107364439) (q := 7) (e := 1) (k := 30015337777)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 2) : False := by
  simp only [cb2] at h
  exact not_sum_two_sq (m := 210107364435) (q := 872231) (e := 1) (k := 240885)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 3) : False := by
  simp only [cb2, cb3] at h
  exact not_sum_two_sq (m := 210107364421) (q := 1019) (e := 1) (k := 206189759)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 4) : False := by
  simp only [cb2, cb4] at h
  exact not_sum_two_sq (m := 210107364371) (q := 59) (e := 1) (k := 3561141769)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 5) : False := by
  simp only [cb2, cb5] at h
  exact not_sum_two_sq (m := 210107364189) (q := 3) (e := 1) (k := 70035788063)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 6) : False := by
  simp only [cb2, cb6] at h
  exact not_sum_two_sq (m := 210107363517) (q := 2011) (e := 1) (k := 104479047)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 7) : False := by
  simp only [cb2, cb7] at h
  exact not_sum_two_sq (m := 210107361009) (q := 3) (e := 1) (k := 70035787003)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 8) : False := by
  simp only [cb2, cb8] at h
  exact not_sum_two_sq (m := 210107351571) (q := 3) (e := 1) (k := 70035783857)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 9) : False := by
  simp only [cb2, cb9] at h
  exact not_sum_two_sq (m := 210107315821) (q := 43) (e := 1) (k := 4886216647)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 10) : False := by
  simp only [cb2, cb10] at h
  exact not_sum_two_sq (m := 210107179685) (q := 19) (e := 1) (k := 11058272615)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 11) : False := by
  simp only [cb2, cb11] at h
  exact not_sum_two_sq (m := 210106659009) (q := 3) (e := 1) (k := 70035553003)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 12) : False := by
  simp only [cb2, cb12] at h
  exact not_sum_two_sq (m := 210104660285) (q := 19) (e := 1) (k := 11058140015)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 13) : False := by
  simp only [cb2, cb13] at h
  exact not_sum_two_sq (m := 210096963841) (q := 19) (e := 1) (k := 11057734939)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 14) : False := by
  simp only [cb2, cb14] at h
  exact not_sum_two_sq (m := 210067247841) (q := 3) (e := 1) (k := 70022415947)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 15) : False := by
  simp only [cb2, cb15] at h
  exact not_sum_two_sq (m := 209952246921) (q := 3) (e := 1) (k := 69984082307)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 16) : False := by
  simp only [cb2, cb16] at h
  exact not_sum_two_sq (m := 209506284051) (q := 3) (e := 1) (k := 69835428017)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 17) : False := by
  simp only [cb2, cb17] at h
  exact not_sum_two_sq (m := 207773758221) (q := 3) (e := 1) (k := 69257919407)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 18) : False := by
  simp only [cb2, cb18] at h
  exact not_sum_two_sq (m := 201032229141) (q := 179) (e := 1) (k := 1123085079)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 19) : False := by
  simp only [cb2, cb19] at h
  exact not_sum_two_sq (m := 174762100641) (q := 3) (e := 1) (k := 58254033547)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_2_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 2 + Nat.centralBinom 20) : False := by
  simp only [cb2, cb20] at h
  exact not_sum_two_sq (m := 72260835621) (q := 3) (e := 1) (k := 24086945207)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 0) : False := by
  simp only [cb3, cb0] at h
  exact not_sum_two_sq (m := 210107364426) (q := 3) (e := 3) (k := 7781754238)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 1) : False := by
  simp only [cb3, cb1] at h
  exact not_sum_two_sq (m := 210107364425) (q := 7) (e := 1) (k := 30015337775)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 2) : False := by
  simp only [cb3, cb2] at h
  exact not_sum_two_sq (m := 210107364421) (q := 1019) (e := 1) (k := 206189759)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 3) : False := by
  simp only [cb3] at h
  exact not_sum_two_sq (m := 210107364407) (q := 83) (e := 1) (k := 2531414029)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 4) : False := by
  simp only [cb3, cb4] at h
  exact not_sum_two_sq (m := 210107364357) (q := 3) (e := 1) (k := 70035788119)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 5) : False := by
  simp only [cb3, cb5] at h
  exact not_sum_two_sq (m := 210107364175) (q := 19) (e := 1) (k := 11058282325)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 6) : False := by
  simp only [cb3, cb6] at h
  exact not_sum_two_sq (m := 210107363503) (q := 23) (e := 1) (k := 9135102761)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 7) : False := by
  simp only [cb3, cb7] at h
  exact not_sum_two_sq (m := 210107360995) (q := 7) (e := 1) (k := 30015337285)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 8) : False := by
  simp only [cb3, cb8] at h
  exact not_sum_two_sq (m := 210107351557) (q := 23027) (e := 1) (k := 9124391)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 9) : False := by
  simp only [cb3, cb9] at h
  exact not_sum_two_sq (m := 210107315807) (q := 2671) (e := 1) (k := 78662417)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 10) : False := by
  simp only [cb3, cb10] at h
  exact not_sum_two_sq (m := 210107179671) (q := 3) (e := 1) (k := 70035726557)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 11) : False := by
  simp only [cb3, cb11] at h
  exact not_sum_two_sq (m := 210106658995) (q := 2471843047) (e := 1) (k := 85)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 12) : False := by
  simp only [cb3, cb12] at h
  exact not_sum_two_sq (m := 210104660271) (q := 3) (e := 1) (k := 70034886757)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 13) : False := by
  simp only [cb3, cb13] at h
  exact not_sum_two_sq (m := 210096963827) (q := 131) (e := 1) (k := 1603793617)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 14) : False := by
  simp only [cb3, cb14] at h
  exact not_sum_two_sq (m := 210067247827) (q := 439) (e := 1) (k := 478513093)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 15) : False := by
  simp only [cb3, cb15] at h
  exact not_sum_two_sq (m := 209952246907) (q := 55882951) (e := 1) (k := 3757)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 16) : False := by
  simp only [cb3, cb16] at h
  exact not_sum_two_sq (m := 209506284037) (q := 31) (e := 1) (k := 6758267227)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 17) : False := by
  simp only [cb3, cb17] at h
  exact not_sum_two_sq (m := 207773758207) (q := 31) (e := 1) (k := 6702379297)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 18) : False := by
  simp only [cb3, cb18] at h
  exact not_sum_two_sq (m := 201032229127) (q := 31) (e := 1) (k := 6484910617)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 19) : False := by
  simp only [cb3, cb19] at h
  exact not_sum_two_sq (m := 174762100627) (q := 31) (e := 1) (k := 5637487117)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_3_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 3 + Nat.centralBinom 20) : False := by
  simp only [cb3, cb20] at h
  exact not_sum_two_sq (m := 72260835607) (q := 31) (e := 1) (k := 2330994697)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 0) : False := by
  simp only [cb4, cb0] at h
  exact not_sum_two_sq (m := 210107364376) (q := 7) (e := 1) (k := 30015337768)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 1) : False := by
  simp only [cb4, cb1] at h
  exact not_sum_two_sq (m := 210107364375) (q := 3) (e := 1) (k := 70035788125)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 2) : False := by
  simp only [cb4, cb2] at h
  exact not_sum_two_sq (m := 210107364371) (q := 59) (e := 1) (k := 3561141769)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 3) : False := by
  simp only [cb4, cb3] at h
  exact not_sum_two_sq (m := 210107364357) (q := 3) (e := 1) (k := 70035788119)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 4) : False := by
  simp only [cb4] at h
  exact not_sum_two_sq (m := 210107364307) (q := 210107364307) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 5) : False := by
  simp only [cb4, cb5] at h
  exact not_sum_two_sq (m := 210107364125) (q := 24379) (e := 1) (k := 8618375)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 6) : False := by
  simp only [cb4, cb6] at h
  exact not_sum_two_sq (m := 210107363453) (q := 19) (e := 1) (k := 11058282287)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 7) : False := by
  simp only [cb4, cb7] at h
  exact not_sum_two_sq (m := 210107360945) (q := 19) (e := 1) (k := 11058282155)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 8) : False := by
  simp only [cb4, cb8] at h
  exact not_sum_two_sq (m := 210107351507) (q := 47) (e := 1) (k := 4470369181)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 9) : False := by
  simp only [cb4, cb9] at h
  exact not_sum_two_sq (m := 210107315757) (q := 3) (e := 1) (k := 70035771919)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 10) : False := by
  simp only [cb4, cb10] at h
  exact not_sum_two_sq (m := 210107179621) (q := 71) (e := 1) (k := 2959256051)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 11) : False := by
  simp only [cb4, cb11] at h
  exact not_sum_two_sq (m := 210106658945) (q := 107) (e := 1) (k := 1963613635)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 12) : False := by
  simp only [cb4, cb12] at h
  exact not_sum_two_sq (m := 210104660221) (q := 23) (e := 1) (k := 9134985227)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 13) : False := by
  simp only [cb4, cb13] at h
  exact not_sum_two_sq (m := 210096963777) (q := 3) (e := 1) (k := 70032321259)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 14) : False := by
  simp only [cb4, cb14] at h
  exact not_sum_two_sq (m := 210067247777) (q := 23) (e := 1) (k := 9133358599)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 15) : False := by
  simp only [cb4, cb15] at h
  exact not_sum_two_sq (m := 209952246857) (q := 23) (e := 1) (k := 9128358559)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 16) : False := by
  simp only [cb4, cb16] at h
  exact not_sum_two_sq (m := 209506283987) (q := 7) (e := 1) (k := 29929469141)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 17) : False := by
  simp only [cb4, cb17] at h
  exact not_sum_two_sq (m := 207773758157) (q := 7) (e := 1) (k := 29681965451)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 18) : False := by
  simp only [cb4, cb18] at h
  exact not_sum_two_sq (m := 201032229077) (q := 23) (e := 1) (k := 8740531699)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 19) : False := by
  simp only [cb4, cb19] at h
  exact not_sum_two_sq (m := 174762100577) (q := 23) (e := 1) (k := 7598352199)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_4_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 4 + Nat.centralBinom 20) : False := by
  simp only [cb4, cb20] at h
  exact not_sum_two_sq (m := 72260835557) (q := 1511) (e := 1) (k := 47823187)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 0) : False := by
  simp only [cb5, cb0] at h
  exact not_sum_two_sq (m := 210107364194) (q := 7) (e := 1) (k := 30015337742)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 1) : False := by
  simp only [cb5, cb1] at h
  exact not_sum_two_sq (m := 210107364193) (q := 23) (e := 1) (k := 9135102791)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 2) : False := by
  simp only [cb5, cb2] at h
  exact not_sum_two_sq (m := 210107364189) (q := 3) (e := 1) (k := 70035788063)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 3) : False := by
  simp only [cb5, cb3] at h
  exact not_sum_two_sq (m := 210107364175) (q := 19) (e := 1) (k := 11058282325)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 4) : False := by
  simp only [cb5, cb4] at h
  exact not_sum_two_sq (m := 210107364125) (q := 24379) (e := 1) (k := 8618375)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 5) : False := by
  simp only [cb5] at h
  exact not_sum_two_sq (m := 210107363943) (q := 3) (e := 1) (k := 70035787981)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 6) : False := by
  simp only [cb5, cb6] at h
  exact not_sum_two_sq (m := 210107363271) (q := 3) (e := 1) (k := 70035787757)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 7) : False := by
  simp only [cb5, cb7] at h
  exact not_sum_two_sq (m := 210107360763) (q := 23345262307) (e := 1) (k := 9)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 8) : False := by
  simp only [cb5, cb8] at h
  exact not_sum_two_sq (m := 210107351325) (q := 3) (e := 1) (k := 70035783775)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 9) : False := by
  simp only [cb5, cb9] at h
  exact not_sum_two_sq (m := 210107315575) (q := 37243) (e := 1) (k := 5641525)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 10) : False := by
  simp only [cb5, cb10] at h
  exact not_sum_two_sq (m := 210107179439) (q := 1533629047) (e := 1) (k := 137)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 11) : False := by
  simp only [cb5, cb11] at h
  exact not_sum_two_sq (m := 210106658763) (q := 29207) (e := 1) (k := 7193709)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 12) : False := by
  simp only [cb5, cb12] at h
  exact not_sum_two_sq (m := 210104660039) (q := 210104660039) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 13) : False := by
  simp only [cb5, cb13] at h
  exact not_sum_two_sq (m := 210096963595) (q := 42019392719) (e := 1) (k := 5)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 14) : False := by
  simp only [cb5, cb14] at h
  exact not_sum_two_sq (m := 210067247595) (q := 3) (e := 1) (k := 70022415865)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 15) : False := by
  simp only [cb5, cb15] at h
  exact not_sum_two_sq (m := 209952246675) (q := 3) (e := 1) (k := 69984082225)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 16) : False := by
  simp only [cb5, cb16] at h
  exact not_sum_two_sq (m := 209506283805) (q := 3) (e := 1) (k := 69835427935)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 17) : False := by
  simp only [cb5, cb17] at h
  exact not_sum_two_sq (m := 207773757975) (q := 3) (e := 1) (k := 69257919325)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 18) : False := by
  simp only [cb5, cb18] at h
  exact not_sum_two_sq (m := 201032228895) (q := 3) (e := 1) (k := 67010742965)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 19) : False := by
  simp only [cb5, cb19] at h
  exact not_sum_two_sq (m := 174762100395) (q := 431511359) (e := 1) (k := 405)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_5_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 5 + Nat.centralBinom 20) : False := by
  simp only [cb5, cb20] at h
  exact not_sum_two_sq (m := 72260835375) (q := 3) (e := 1) (k := 24086945125)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 0) : False := by
  simp only [cb6, cb0] at h
  exact not_sum_two_sq (m := 210107363522) (q := 1831) (e := 1) (k := 114750062)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 1) : False := by
  simp only [cb6, cb1] at h
  exact not_sum_two_sq (m := 210107363521) (q := 11) (e := 1) (k := 19100669411)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 2) : False := by
  simp only [cb6, cb2] at h
  exact not_sum_two_sq (m := 210107363517) (q := 2011) (e := 1) (k := 104479047)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 3) : False := by
  simp only [cb6, cb3] at h
  exact not_sum_two_sq (m := 210107363503) (q := 23) (e := 1) (k := 9135102761)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 4) : False := by
  simp only [cb6, cb4] at h
  exact not_sum_two_sq (m := 210107363453) (q := 19) (e := 1) (k := 11058282287)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 5) : False := by
  simp only [cb6, cb5] at h
  exact not_sum_two_sq (m := 210107363271) (q := 3) (e := 1) (k := 70035787757)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 6) : False := by
  simp only [cb6] at h
  exact not_sum_two_sq (m := 210107362599) (q := 47) (e := 1) (k := 4470369417)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 7) : False := by
  simp only [cb6, cb7] at h
  exact not_sum_two_sq (m := 210107360091) (q := 3) (e := 1) (k := 70035786697)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 8) : False := by
  simp only [cb6, cb8] at h
  exact not_sum_two_sq (m := 210107350653) (q := 3) (e := 1) (k := 70035783551)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 9) : False := by
  simp only [cb6, cb9] at h
  exact not_sum_two_sq (m := 210107314903) (q := 310350539) (e := 1) (k := 677)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 10) : False := by
  simp only [cb6, cb10] at h
  exact not_sum_two_sq (m := 210107178767) (q := 23) (e := 1) (k := 9135094729)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 11) : False := by
  simp only [cb6, cb11] at h
  exact not_sum_two_sq (m := 210106658091) (q := 3) (e := 1) (k := 70035552697)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 12) : False := by
  simp only [cb6, cb12] at h
  exact not_sum_two_sq (m := 210104659367) (q := 31) (e := 1) (k := 6777569657)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 13) : False := by
  simp only [cb6, cb13] at h
  exact not_sum_two_sq (m := 210096962923) (q := 210096962923) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 14) : False := by
  simp only [cb6, cb14] at h
  exact not_sum_two_sq (m := 210067246923) (q := 3) (e := 1) (k := 70022415641)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 15) : False := by
  simp only [cb6, cb15] at h
  exact not_sum_two_sq (m := 209952246003) (q := 3) (e := 1) (k := 69984082001)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 16) : False := by
  simp only [cb6, cb16] at h
  exact not_sum_two_sq (m := 209506283133) (q := 3) (e := 1) (k := 69835427711)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 17) : False := by
  simp only [cb6, cb17] at h
  exact not_sum_two_sq (m := 207773757303) (q := 3) (e := 1) (k := 69257919101)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 18) : False := by
  simp only [cb6, cb18] at h
  exact not_sum_two_sq (m := 201032228223) (q := 22336914247) (e := 1) (k := 9)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 19) : False := by
  simp only [cb6, cb19] at h
  exact not_sum_two_sq (m := 174762099723) (q := 3) (e := 1) (k := 58254033241)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_6_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 6 + Nat.centralBinom 20) : False := by
  simp only [cb6, cb20] at h
  exact not_sum_two_sq (m := 72260834703) (q := 3) (e := 1) (k := 24086944901)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 0) : False := by
  simp only [cb7, cb0] at h
  exact not_sum_two_sq (m := 210107361014) (q := 43) (e := 1) (k := 4886217698)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 1) : False := by
  simp only [cb7, cb1] at h
  exact not_sum_two_sq (m := 210107361013) (q := 11) (e := 1) (k := 19100669183)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 2) : False := by
  simp only [cb7, cb2] at h
  exact not_sum_two_sq (m := 210107361009) (q := 3) (e := 1) (k := 70035787003)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 3) : False := by
  simp only [cb7, cb3] at h
  exact not_sum_two_sq (m := 210107360995) (q := 7) (e := 1) (k := 30015337285)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 4) : False := by
  simp only [cb7, cb4] at h
  exact not_sum_two_sq (m := 210107360945) (q := 19) (e := 1) (k := 11058282155)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 5) : False := by
  simp only [cb7, cb5] at h
  exact not_sum_two_sq (m := 210107360763) (q := 23345262307) (e := 1) (k := 9)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 6) : False := by
  simp only [cb7, cb6] at h
  exact not_sum_two_sq (m := 210107360091) (q := 3) (e := 1) (k := 70035786697)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 7) : False := by
  simp only [cb7] at h
  exact not_sum_two_sq (m := 210107357583) (q := 3) (e := 1) (k := 70035785861)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 8) : False := by
  simp only [cb7, cb8] at h
  exact not_sum_two_sq (m := 210107348145) (q := 3) (e := 3) (k := 7781753635)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 9) : False := by
  simp only [cb7, cb9] at h
  exact not_sum_two_sq (m := 210107312395) (q := 4519) (e := 1) (k := 46494205)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 10) : False := by
  simp only [cb7, cb10] at h
  exact not_sum_two_sq (m := 210107176259) (q := 42249583) (e := 1) (k := 4973)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 11) : False := by
  simp only [cb7, cb11] at h
  exact not_sum_two_sq (m := 210106655583) (q := 3) (e := 1) (k := 70035551861)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 12) : False := by
  simp only [cb7, cb12] at h
  exact not_sum_two_sq (m := 210104656859) (q := 827) (e := 1) (k := 254056417)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 13) : False := by
  simp only [cb7, cb13] at h
  exact not_sum_two_sq (m := 210096960415) (q := 42019392083) (e := 1) (k := 5)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 14) : False := by
  simp only [cb7, cb14] at h
  exact not_sum_two_sq (m := 210067244415) (q := 7) (e := 1) (k := 30009606345)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 15) : False := by
  simp only [cb7, cb15] at h
  exact not_sum_two_sq (m := 209952243495) (q := 4665605411) (e := 1) (k := 45)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 16) : False := by
  simp only [cb7, cb16] at h
  exact not_sum_two_sq (m := 209506280625) (q := 3) (e := 3) (k := 7759491875)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 17) : False := by
  simp only [cb7, cb17] at h
  exact not_sum_two_sq (m := 207773754795) (q := 292283) (e := 1) (k := 710865)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 18) : False := by
  simp only [cb7, cb18] at h
  exact not_sum_two_sq (m := 201032225715) (q := 3) (e := 1) (k := 67010741905)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 19) : False := by
  simp only [cb7, cb19] at h
  exact not_sum_two_sq (m := 174762097215) (q := 3) (e := 1) (k := 58254032405)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_7_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 7 + Nat.centralBinom 20) : False := by
  simp only [cb7, cb20] at h
  exact not_sum_two_sq (m := 72260832195) (q := 1605796271) (e := 1) (k := 45)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 0) : False := by
  simp only [cb8, cb0] at h
  exact not_sum_two_sq (m := 210107351576) (q := 26263418947) (e := 1) (k := 8)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 1) : False := by
  simp only [cb8, cb1] at h
  exact not_sum_two_sq (m := 210107351575) (q := 11) (e := 1) (k := 19100668325)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 2) : False := by
  simp only [cb8, cb2] at h
  exact not_sum_two_sq (m := 210107351571) (q := 3) (e := 1) (k := 70035783857)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 3) : False := by
  simp only [cb8, cb3] at h
  exact not_sum_two_sq (m := 210107351557) (q := 23027) (e := 1) (k := 9124391)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 4) : False := by
  simp only [cb8, cb4] at h
  exact not_sum_two_sq (m := 210107351507) (q := 47) (e := 1) (k := 4470369181)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 5) : False := by
  simp only [cb8, cb5] at h
  exact not_sum_two_sq (m := 210107351325) (q := 3) (e := 1) (k := 70035783775)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 6) : False := by
  simp only [cb8, cb6] at h
  exact not_sum_two_sq (m := 210107350653) (q := 3) (e := 1) (k := 70035783551)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 7) : False := by
  simp only [cb8, cb7] at h
  exact not_sum_two_sq (m := 210107348145) (q := 3) (e := 3) (k := 7781753635)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 8) : False := by
  simp only [cb8] at h
  exact not_sum_two_sq (m := 210107338707) (q := 3) (e := 1) (k := 70035779569)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 9) : False := by
  simp only [cb8, cb9] at h
  exact not_sum_two_sq (m := 210107302957) (q := 19) (e := 1) (k := 11058279103)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 10) : False := by
  simp only [cb8, cb10] at h
  exact not_sum_two_sq (m := 210107166821) (q := 67) (e := 1) (k := 3135927863)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 11) : False := by
  simp only [cb8, cb11] at h
  exact not_sum_two_sq (m := 210106646145) (q := 3) (e := 3) (k := 7781727635)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 12) : False := by
  simp only [cb8, cb12] at h
  exact not_sum_two_sq (m := 210104647421) (q := 59) (e := 1) (k := 3561095719)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 13) : False := by
  simp only [cb8, cb13] at h
  exact not_sum_two_sq (m := 210096950977) (q := 2447) (e := 1) (k := 85858991)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 14) : False := by
  simp only [cb8, cb14] at h
  exact not_sum_two_sq (m := 210067234977) (q := 3) (e := 1) (k := 70022411659)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 15) : False := by
  simp only [cb8, cb15] at h
  exact not_sum_two_sq (m := 209952234057) (q := 3) (e := 1) (k := 69984078019)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 16) : False := by
  simp only [cb8, cb16] at h
  exact not_sum_two_sq (m := 209506271187) (q := 3) (e := 1) (k := 69835423729)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 17) : False := by
  simp only [cb8, cb17] at h
  exact not_sum_two_sq (m := 207773745357) (q := 3) (e := 1) (k := 69257915119)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 18) : False := by
  simp only [cb8, cb18] at h
  exact not_sum_two_sq (m := 201032216277) (q := 3) (e := 1) (k := 67010738759)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 19) : False := by
  simp only [cb8, cb19] at h
  exact not_sum_two_sq (m := 174762087777) (q := 7699) (e := 1) (k := 22699323)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_8_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 8 + Nat.centralBinom 20) : False := by
  simp only [cb8, cb20] at h
  exact not_sum_two_sq (m := 72260822757) (q := 3) (e := 1) (k := 24086940919)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 0) : False := by
  simp only [cb9, cb0] at h
  exact not_sum_two_sq (m := 210107315826) (q := 3) (e := 3) (k := 7781752438)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 1) : False := by
  simp only [cb9, cb1] at h
  exact not_sum_two_sq (m := 210107315825) (q := 11) (e := 1) (k := 19100665075)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 2) : False := by
  simp only [cb9, cb2] at h
  exact not_sum_two_sq (m := 210107315821) (q := 43) (e := 1) (k := 4886216647)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 3) : False := by
  simp only [cb9, cb3] at h
  exact not_sum_two_sq (m := 210107315807) (q := 2671) (e := 1) (k := 78662417)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 4) : False := by
  simp only [cb9, cb4] at h
  exact not_sum_two_sq (m := 210107315757) (q := 3) (e := 1) (k := 70035771919)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 5) : False := by
  simp only [cb9, cb5] at h
  exact not_sum_two_sq (m := 210107315575) (q := 37243) (e := 1) (k := 5641525)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 6) : False := by
  simp only [cb9, cb6] at h
  exact not_sum_two_sq (m := 210107314903) (q := 310350539) (e := 1) (k := 677)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 7) : False := by
  simp only [cb9, cb7] at h
  exact not_sum_two_sq (m := 210107312395) (q := 4519) (e := 1) (k := 46494205)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 8) : False := by
  simp only [cb9, cb8] at h
  exact not_sum_two_sq (m := 210107302957) (q := 19) (e := 1) (k := 11058279103)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 9) : False := by
  simp only [cb9] at h
  exact not_sum_two_sq (m := 210107267207) (q := 210107267207) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 10) : False := by
  simp only [cb9, cb10] at h
  exact not_sum_two_sq (m := 210107131071) (q := 3) (e := 1) (k := 70035710357)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 11) : False := by
  simp only [cb9, cb11] at h
  exact not_sum_two_sq (m := 210106610395) (q := 11) (e := 1) (k := 19100600945)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 12) : False := by
  simp only [cb9, cb12] at h
  exact not_sum_two_sq (m := 210104611671) (q := 3) (e := 1) (k := 70034870557)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 13) : False := by
  simp only [cb9, cb13] at h
  exact not_sum_two_sq (m := 210096915227) (q := 6563) (e := 1) (k := 32012329)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 14) : False := by
  simp only [cb9, cb14] at h
  exact not_sum_two_sq (m := 210067199227) (q := 414991) (e := 1) (k := 506197)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 15) : False := by
  simp only [cb9, cb15] at h
  exact not_sum_two_sq (m := 209952198307) (q := 7830239) (e := 1) (k := 26813)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 16) : False := by
  simp only [cb9, cb16] at h
  exact not_sum_two_sq (m := 209506235437) (q := 59) (e := 1) (k := 3550953143)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 17) : False := by
  simp only [cb9, cb17] at h
  exact not_sum_two_sq (m := 207773709607) (q := 199) (e := 1) (k := 1044088993)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 18) : False := by
  simp only [cb9, cb18] at h
  exact not_sum_two_sq (m := 201032180527) (q := 43) (e := 1) (k := 4675166989)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 19) : False := by
  simp only [cb9, cb19] at h
  exact not_sum_two_sq (m := 174762052027) (q := 179) (e := 1) (k := 976324313)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_9_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 9 + Nat.centralBinom 20) : False := by
  simp only [cb9, cb20] at h
  exact not_sum_two_sq (m := 72260787007) (q := 72260787007) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 0) : False := by
  simp only [cb10, cb0] at h
  exact not_sum_two_sq (m := 210107179690) (q := 191) (e := 1) (k := 1100037590)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 1) : False := by
  simp only [cb10, cb1] at h
  exact not_sum_two_sq (m := 210107179689) (q := 3) (e := 1) (k := 70035726563)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 2) : False := by
  simp only [cb10, cb2] at h
  exact not_sum_two_sq (m := 210107179685) (q := 19) (e := 1) (k := 11058272615)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 3) : False := by
  simp only [cb10, cb3] at h
  exact not_sum_two_sq (m := 210107179671) (q := 3) (e := 1) (k := 70035726557)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 4) : False := by
  simp only [cb10, cb4] at h
  exact not_sum_two_sq (m := 210107179621) (q := 71) (e := 1) (k := 2959256051)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 5) : False := by
  simp only [cb10, cb5] at h
  exact not_sum_two_sq (m := 210107179439) (q := 1533629047) (e := 1) (k := 137)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 6) : False := by
  simp only [cb10, cb6] at h
  exact not_sum_two_sq (m := 210107178767) (q := 23) (e := 1) (k := 9135094729)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 7) : False := by
  simp only [cb10, cb7] at h
  exact not_sum_two_sq (m := 210107176259) (q := 42249583) (e := 1) (k := 4973)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 8) : False := by
  simp only [cb10, cb8] at h
  exact not_sum_two_sq (m := 210107166821) (q := 67) (e := 1) (k := 3135927863)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 9) : False := by
  simp only [cb10, cb9] at h
  exact not_sum_two_sq (m := 210107131071) (q := 3) (e := 1) (k := 70035710357)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 10) : False := by
  simp only [cb10] at h
  exact not_sum_two_sq (m := 210106994935) (q := 42021398987) (e := 1) (k := 5)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 11) : False := by
  simp only [cb10, cb11] at h
  exact not_sum_two_sq (m := 210106474259) (q := 11) (e := 1) (k := 19100588569)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 12) : False := by
  simp only [cb10, cb12] at h
  exact not_sum_two_sq (m := 210104475535) (q := 1448996383) (e := 1) (k := 145)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 13) : False := by
  simp only [cb10, cb13] at h
  exact not_sum_two_sq (m := 210096779091) (q := 3) (e := 1) (k := 70032259697)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 14) : False := by
  simp only [cb10, cb14] at h
  exact not_sum_two_sq (m := 210067063091) (q := 43) (e := 1) (k := 4885280537)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 15) : False := by
  simp only [cb10, cb15] at h
  exact not_sum_two_sq (m := 209952062171) (q := 113548979) (e := 1) (k := 1849)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 16) : False := by
  simp only [cb10, cb16] at h
  exact not_sum_two_sq (m := 209506099301) (q := 71) (e := 1) (k := 2950790131)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 17) : False := by
  simp only [cb10, cb17] at h
  exact not_sum_two_sq (m := 207773573471) (q := 823) (e := 1) (k := 252458777)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 18) : False := by
  simp only [cb10, cb18] at h
  exact not_sum_two_sq (m := 201032044391) (q := 2072495303) (e := 1) (k := 97)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 19) : False := by
  simp only [cb10, cb19] at h
  exact not_sum_two_sq (m := 174761915891) (q := 174761915891) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_10_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 10 + Nat.centralBinom 20) : False := by
  simp only [cb10, cb20] at h
  exact not_sum_two_sq (m := 72260650871) (q := 1363408507) (e := 1) (k := 53)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 0) : False := by
  simp only [cb11, cb0] at h
  exact not_sum_two_sq (m := 210106659014) (q := 7) (e := 1) (k := 30015237002)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 1) : False := by
  simp only [cb11, cb1] at h
  exact not_sum_two_sq (m := 210106659013) (q := 23) (e := 1) (k := 9135072131)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 2) : False := by
  simp only [cb11, cb2] at h
  exact not_sum_two_sq (m := 210106659009) (q := 3) (e := 1) (k := 70035553003)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 3) : False := by
  simp only [cb11, cb3] at h
  exact not_sum_two_sq (m := 210106658995) (q := 2471843047) (e := 1) (k := 85)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 4) : False := by
  simp only [cb11, cb4] at h
  exact not_sum_two_sq (m := 210106658945) (q := 107) (e := 1) (k := 1963613635)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 5) : False := by
  simp only [cb11, cb5] at h
  exact not_sum_two_sq (m := 210106658763) (q := 29207) (e := 1) (k := 7193709)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 6) : False := by
  simp only [cb11, cb6] at h
  exact not_sum_two_sq (m := 210106658091) (q := 3) (e := 1) (k := 70035552697)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 7) : False := by
  simp only [cb11, cb7] at h
  exact not_sum_two_sq (m := 210106655583) (q := 3) (e := 1) (k := 70035551861)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 8) : False := by
  simp only [cb11, cb8] at h
  exact not_sum_two_sq (m := 210106646145) (q := 3) (e := 3) (k := 7781727635)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 9) : False := by
  simp only [cb11, cb9] at h
  exact not_sum_two_sq (m := 210106610395) (q := 11) (e := 1) (k := 19100600945)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 10) : False := by
  simp only [cb11, cb10] at h
  exact not_sum_two_sq (m := 210106474259) (q := 11) (e := 1) (k := 19100588569)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 11) : False := by
  simp only [cb11] at h
  exact not_sum_two_sq (m := 210105953583) (q := 3) (e := 1) (k := 70035317861)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 12) : False := by
  simp only [cb11, cb12] at h
  exact not_sum_two_sq (m := 210103954859) (q := 210103954859) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 13) : False := by
  simp only [cb11, cb13] at h
  exact not_sum_two_sq (m := 210096258415) (q := 453199) (e := 1) (k := 463585)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 14) : False := by
  simp only [cb11, cb14] at h
  exact not_sum_two_sq (m := 210066542415) (q := 4668145387) (e := 1) (k := 45)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 15) : False := by
  simp only [cb11, cb15] at h
  exact not_sum_two_sq (m := 209951541495) (q := 4665589811) (e := 1) (k := 45)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 16) : False := by
  simp only [cb11, cb16] at h
  exact not_sum_two_sq (m := 209505578625) (q := 3) (e := 7) (k := 95795875)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 17) : False := by
  simp only [cb11, cb17] at h
  exact not_sum_two_sq (m := 207773052795) (q := 7) (e := 1) (k := 29681864685)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 18) : False := by
  simp only [cb11, cb18] at h
  exact not_sum_two_sq (m := 201031523715) (q := 3) (e := 1) (k := 67010507905)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 19) : False := by
  simp only [cb11, cb19] at h
  exact not_sum_two_sq (m := 174761395215) (q := 3) (e := 1) (k := 58253798405)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_11_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 11 + Nat.centralBinom 20) : False := by
  simp only [cb11, cb20] at h
  exact not_sum_two_sq (m := 72260130195) (q := 11) (e := 1) (k := 6569102745)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 0) : False := by
  simp only [cb12, cb0] at h
  exact not_sum_two_sq (m := 210104660290) (q := 7) (e := 3) (k := 612550030)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 1) : False := by
  simp only [cb12, cb1] at h
  exact not_sum_two_sq (m := 210104660289) (q := 3) (e := 1) (k := 70034886763)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 2) : False := by
  simp only [cb12, cb2] at h
  exact not_sum_two_sq (m := 210104660285) (q := 19) (e := 1) (k := 11058140015)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 3) : False := by
  simp only [cb12, cb3] at h
  exact not_sum_two_sq (m := 210104660271) (q := 3) (e := 1) (k := 70034886757)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 4) : False := by
  simp only [cb12, cb4] at h
  exact not_sum_two_sq (m := 210104660221) (q := 23) (e := 1) (k := 9134985227)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 5) : False := by
  simp only [cb12, cb5] at h
  exact not_sum_two_sq (m := 210104660039) (q := 210104660039) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 6) : False := by
  simp only [cb12, cb6] at h
  exact not_sum_two_sq (m := 210104659367) (q := 31) (e := 1) (k := 6777569657)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 7) : False := by
  simp only [cb12, cb7] at h
  exact not_sum_two_sq (m := 210104656859) (q := 827) (e := 1) (k := 254056417)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 8) : False := by
  simp only [cb12, cb8] at h
  exact not_sum_two_sq (m := 210104647421) (q := 59) (e := 1) (k := 3561095719)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 9) : False := by
  simp only [cb12, cb9] at h
  exact not_sum_two_sq (m := 210104611671) (q := 3) (e := 1) (k := 70034870557)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 10) : False := by
  simp only [cb12, cb10] at h
  exact not_sum_two_sq (m := 210104475535) (q := 1448996383) (e := 1) (k := 145)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 11) : False := by
  simp only [cb12, cb11] at h
  exact not_sum_two_sq (m := 210103954859) (q := 210103954859) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 12) : False := by
  simp only [cb12] at h
  exact not_sum_two_sq (m := 210101956135) (q := 551963) (e := 1) (k := 380645)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 13) : False := by
  simp only [cb12, cb13] at h
  exact not_sum_two_sq (m := 210094259691) (q := 3) (e := 1) (k := 70031419897)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 14) : False := by
  simp only [cb12, cb14] at h
  exact not_sum_two_sq (m := 210064543691) (q := 99415307) (e := 1) (k := 2113)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 15) : False := by
  simp only [cb12, cb15] at h
  exact not_sum_two_sq (m := 209949542771) (q := 79) (e := 1) (k := 2657589149)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 16) : False := by
  simp only [cb12, cb16] at h
  exact not_sum_two_sq (m := 209503579901) (q := 7) (e := 1) (k := 29929082843)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 17) : False := by
  simp only [cb12, cb17] at h
  exact not_sum_two_sq (m := 207771054071) (q := 7) (e := 1) (k := 29681579153)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 18) : False := by
  simp only [cb12, cb18] at h
  exact not_sum_two_sq (m := 201029524991) (q := 201029524991) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 19) : False := by
  simp only [cb12, cb19] at h
  exact not_sum_two_sq (m := 174759396491) (q := 443) (e := 1) (k := 394490737)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_12_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 12 + Nat.centralBinom 20) : False := by
  simp only [cb12, cb20] at h
  exact not_sum_two_sq (m := 72258131471) (q := 103) (e := 1) (k := 701535257)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 0) : False := by
  simp only [cb13, cb0] at h
  exact not_sum_two_sq (m := 210096963846) (q := 7) (e := 1) (k := 30013851978)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 1) : False := by
  simp only [cb13, cb1] at h
  exact not_sum_two_sq (m := 210096963845) (q := 179) (e := 1) (k := 1173726055)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 2) : False := by
  simp only [cb13, cb2] at h
  exact not_sum_two_sq (m := 210096963841) (q := 19) (e := 1) (k := 11057734939)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 3) : False := by
  simp only [cb13, cb3] at h
  exact not_sum_two_sq (m := 210096963827) (q := 131) (e := 1) (k := 1603793617)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 4) : False := by
  simp only [cb13, cb4] at h
  exact not_sum_two_sq (m := 210096963777) (q := 3) (e := 1) (k := 70032321259)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 5) : False := by
  simp only [cb13, cb5] at h
  exact not_sum_two_sq (m := 210096963595) (q := 42019392719) (e := 1) (k := 5)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 6) : False := by
  simp only [cb13, cb6] at h
  exact not_sum_two_sq (m := 210096962923) (q := 210096962923) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 7) : False := by
  simp only [cb13, cb7] at h
  exact not_sum_two_sq (m := 210096960415) (q := 42019392083) (e := 1) (k := 5)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 8) : False := by
  simp only [cb13, cb8] at h
  exact not_sum_two_sq (m := 210096950977) (q := 2447) (e := 1) (k := 85858991)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 9) : False := by
  simp only [cb13, cb9] at h
  exact not_sum_two_sq (m := 210096915227) (q := 6563) (e := 1) (k := 32012329)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 10) : False := by
  simp only [cb13, cb10] at h
  exact not_sum_two_sq (m := 210096779091) (q := 3) (e := 1) (k := 70032259697)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 11) : False := by
  simp only [cb13, cb11] at h
  exact not_sum_two_sq (m := 210096258415) (q := 453199) (e := 1) (k := 463585)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 12) : False := by
  simp only [cb13, cb12] at h
  exact not_sum_two_sq (m := 210094259691) (q := 3) (e := 1) (k := 70031419897)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 13) : False := by
  simp only [cb13] at h
  exact not_sum_two_sq (m := 210086563247) (q := 11) (e := 1) (k := 19098778477)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 14) : False := by
  simp only [cb13, cb14] at h
  exact not_sum_two_sq (m := 210056847247) (q := 16158219019) (e := 1) (k := 13)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 15) : False := by
  simp only [cb13, cb15] at h
  exact not_sum_two_sq (m := 209941846327) (q := 277334011) (e := 1) (k := 757)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 16) : False := by
  simp only [cb13, cb16] at h
  exact not_sum_two_sq (m := 209495883457) (q := 3907) (e := 1) (k := 53620651)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 17) : False := by
  simp only [cb13, cb17] at h
  exact not_sum_two_sq (m := 207763357627) (q := 199) (e := 1) (k := 1044036973)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 18) : False := by
  simp only [cb13, cb18] at h
  exact not_sum_two_sq (m := 201021828547) (q := 3539) (e := 1) (k := 56801873)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 19) : False := by
  simp only [cb13, cb19] at h
  exact not_sum_two_sq (m := 174751700047) (q := 174751700047) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_13_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 13 + Nat.centralBinom 20) : False := by
  simp only [cb13, cb20] at h
  exact not_sum_two_sq (m := 72250435027) (q := 83) (e := 1) (k := 870487169)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 0) : False := by
  simp only [cb14, cb0] at h
  exact not_sum_two_sq (m := 210067247846) (q := 23) (e := 1) (k := 9133358602)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 1) : False := by
  simp only [cb14, cb1] at h
  exact not_sum_two_sq (m := 210067247845) (q := 7) (e := 1) (k := 30009606835)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 2) : False := by
  simp only [cb14, cb2] at h
  exact not_sum_two_sq (m := 210067247841) (q := 3) (e := 1) (k := 70022415947)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 3) : False := by
  simp only [cb14, cb3] at h
  exact not_sum_two_sq (m := 210067247827) (q := 439) (e := 1) (k := 478513093)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 4) : False := by
  simp only [cb14, cb4] at h
  exact not_sum_two_sq (m := 210067247777) (q := 23) (e := 1) (k := 9133358599)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 5) : False := by
  simp only [cb14, cb5] at h
  exact not_sum_two_sq (m := 210067247595) (q := 3) (e := 1) (k := 70022415865)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 6) : False := by
  simp only [cb14, cb6] at h
  exact not_sum_two_sq (m := 210067246923) (q := 3) (e := 1) (k := 70022415641)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 7) : False := by
  simp only [cb14, cb7] at h
  exact not_sum_two_sq (m := 210067244415) (q := 7) (e := 1) (k := 30009606345)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 8) : False := by
  simp only [cb14, cb8] at h
  exact not_sum_two_sq (m := 210067234977) (q := 3) (e := 1) (k := 70022411659)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 9) : False := by
  simp only [cb14, cb9] at h
  exact not_sum_two_sq (m := 210067199227) (q := 414991) (e := 1) (k := 506197)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 10) : False := by
  simp only [cb14, cb10] at h
  exact not_sum_two_sq (m := 210067063091) (q := 43) (e := 1) (k := 4885280537)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 11) : False := by
  simp only [cb14, cb11] at h
  exact not_sum_two_sq (m := 210066542415) (q := 4668145387) (e := 1) (k := 45)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 12) : False := by
  simp only [cb14, cb12] at h
  exact not_sum_two_sq (m := 210064543691) (q := 99415307) (e := 1) (k := 2113)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 13) : False := by
  simp only [cb14, cb13] at h
  exact not_sum_two_sq (m := 210056847247) (q := 16158219019) (e := 1) (k := 13)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 14) : False := by
  simp only [cb14] at h
  exact not_sum_two_sq (m := 210027131247) (q := 3) (e := 1) (k := 70009043749)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 15) : False := by
  simp only [cb14, cb15] at h
  exact not_sum_two_sq (m := 209912130327) (q := 3) (e := 1) (k := 69970710109)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 16) : False := by
  simp only [cb14, cb16] at h
  exact not_sum_two_sq (m := 209466167457) (q := 3) (e := 1) (k := 69822055819)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 17) : False := by
  simp only [cb14, cb17] at h
  exact not_sum_two_sq (m := 207733641627) (q := 3) (e := 1) (k := 69244547209)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 18) : False := by
  simp only [cb14, cb18] at h
  exact not_sum_two_sq (m := 200992112547) (q := 3) (e := 1) (k := 66997370849)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 19) : False := by
  simp only [cb14, cb19] at h
  exact not_sum_two_sq (m := 174721984047) (q := 214531) (e := 1) (k := 814437)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_14_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 14 + Nat.centralBinom 20) : False := by
  simp only [cb14, cb20] at h
  exact not_sum_two_sq (m := 72220719027) (q := 3) (e := 1) (k := 24073573009)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 0) : False := by
  simp only [cb15, cb0] at h
  exact not_sum_two_sq (m := 209952246926) (q := 23) (e := 1) (k := 9128358562)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 1) : False := by
  simp only [cb15, cb1] at h
  exact not_sum_two_sq (m := 209952246925) (q := 24223) (e := 1) (k := 8667475)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 2) : False := by
  simp only [cb15, cb2] at h
  exact not_sum_two_sq (m := 209952246921) (q := 3) (e := 1) (k := 69984082307)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 3) : False := by
  simp only [cb15, cb3] at h
  exact not_sum_two_sq (m := 209952246907) (q := 55882951) (e := 1) (k := 3757)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 4) : False := by
  simp only [cb15, cb4] at h
  exact not_sum_two_sq (m := 209952246857) (q := 23) (e := 1) (k := 9128358559)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 5) : False := by
  simp only [cb15, cb5] at h
  exact not_sum_two_sq (m := 209952246675) (q := 3) (e := 1) (k := 69984082225)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 6) : False := by
  simp only [cb15, cb6] at h
  exact not_sum_two_sq (m := 209952246003) (q := 3) (e := 1) (k := 69984082001)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 7) : False := by
  simp only [cb15, cb7] at h
  exact not_sum_two_sq (m := 209952243495) (q := 4665605411) (e := 1) (k := 45)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 8) : False := by
  simp only [cb15, cb8] at h
  exact not_sum_two_sq (m := 209952234057) (q := 3) (e := 1) (k := 69984078019)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 9) : False := by
  simp only [cb15, cb9] at h
  exact not_sum_two_sq (m := 209952198307) (q := 7830239) (e := 1) (k := 26813)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 10) : False := by
  simp only [cb15, cb10] at h
  exact not_sum_two_sq (m := 209952062171) (q := 113548979) (e := 1) (k := 1849)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 11) : False := by
  simp only [cb15, cb11] at h
  exact not_sum_two_sq (m := 209951541495) (q := 4665589811) (e := 1) (k := 45)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 12) : False := by
  simp only [cb15, cb12] at h
  exact not_sum_two_sq (m := 209949542771) (q := 79) (e := 1) (k := 2657589149)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 13) : False := by
  simp only [cb15, cb13] at h
  exact not_sum_two_sq (m := 209941846327) (q := 277334011) (e := 1) (k := 757)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 14) : False := by
  simp only [cb15, cb14] at h
  exact not_sum_two_sq (m := 209912130327) (q := 3) (e := 1) (k := 69970710109)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 15) : False := by
  simp only [cb15] at h
  exact not_sum_two_sq (m := 209797129407) (q := 3) (e := 1) (k := 69932376469)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 16) : False := by
  simp only [cb15, cb16] at h
  exact not_sum_two_sq (m := 209351166537) (q := 3) (e := 1) (k := 69783722179)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 17) : False := by
  simp only [cb15, cb17] at h
  exact not_sum_two_sq (m := 207618640707) (q := 3) (e := 1) (k := 69206213569)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 18) : False := by
  simp only [cb15, cb18] at h
  exact not_sum_two_sq (m := 200877111627) (q := 3) (e := 1) (k := 66959037209)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 19) : False := by
  simp only [cb15, cb19] at h
  exact not_sum_two_sq (m := 174606983127) (q := 22223111) (e := 1) (k := 7857)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_15_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 15 + Nat.centralBinom 20) : False := by
  simp only [cb15, cb20] at h
  exact not_sum_two_sq (m := 72105718107) (q := 3) (e := 1) (k := 24035239369)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 0) : False := by
  simp only [cb16, cb0] at h
  exact not_sum_two_sq (m := 209506284056) (q := 23) (e := 1) (k := 9108968872)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 1) : False := by
  simp only [cb16, cb1] at h
  exact not_sum_two_sq (m := 209506284055) (q := 5231) (e := 1) (k := 40050905)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 2) : False := by
  simp only [cb16, cb2] at h
  exact not_sum_two_sq (m := 209506284051) (q := 3) (e := 1) (k := 69835428017)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 3) : False := by
  simp only [cb16, cb3] at h
  exact not_sum_two_sq (m := 209506284037) (q := 31) (e := 1) (k := 6758267227)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 4) : False := by
  simp only [cb16, cb4] at h
  exact not_sum_two_sq (m := 209506283987) (q := 7) (e := 1) (k := 29929469141)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 5) : False := by
  simp only [cb16, cb5] at h
  exact not_sum_two_sq (m := 209506283805) (q := 3) (e := 1) (k := 69835427935)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 6) : False := by
  simp only [cb16, cb6] at h
  exact not_sum_two_sq (m := 209506283133) (q := 3) (e := 1) (k := 69835427711)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 7) : False := by
  simp only [cb16, cb7] at h
  exact not_sum_two_sq (m := 209506280625) (q := 3) (e := 3) (k := 7759491875)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 8) : False := by
  simp only [cb16, cb8] at h
  exact not_sum_two_sq (m := 209506271187) (q := 3) (e := 1) (k := 69835423729)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 9) : False := by
  simp only [cb16, cb9] at h
  exact not_sum_two_sq (m := 209506235437) (q := 59) (e := 1) (k := 3550953143)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 10) : False := by
  simp only [cb16, cb10] at h
  exact not_sum_two_sq (m := 209506099301) (q := 71) (e := 1) (k := 2950790131)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 11) : False := by
  simp only [cb16, cb11] at h
  exact not_sum_two_sq (m := 209505578625) (q := 3) (e := 7) (k := 95795875)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 12) : False := by
  simp only [cb16, cb12] at h
  exact not_sum_two_sq (m := 209503579901) (q := 7) (e := 1) (k := 29929082843)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 13) : False := by
  simp only [cb16, cb13] at h
  exact not_sum_two_sq (m := 209495883457) (q := 3907) (e := 1) (k := 53620651)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 14) : False := by
  simp only [cb16, cb14] at h
  exact not_sum_two_sq (m := 209466167457) (q := 3) (e := 1) (k := 69822055819)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 15) : False := by
  simp only [cb16, cb15] at h
  exact not_sum_two_sq (m := 209351166537) (q := 3) (e := 1) (k := 69783722179)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 16) : False := by
  simp only [cb16] at h
  exact not_sum_two_sq (m := 208905203667) (q := 3) (e := 1) (k := 69635067889)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 17) : False := by
  simp only [cb16, cb17] at h
  exact not_sum_two_sq (m := 207172677837) (q := 3) (e := 1) (k := 69057559279)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 18) : False := by
  simp only [cb16, cb18] at h
  exact not_sum_two_sq (m := 200431148757) (q := 3) (e := 1) (k := 66810382919)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 19) : False := by
  simp only [cb16, cb19] at h
  exact not_sum_two_sq (m := 174161020257) (q := 7) (e := 1) (k := 24880145751)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_16_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 16 + Nat.centralBinom 20) : False := by
  simp only [cb16, cb20] at h
  exact not_sum_two_sq (m := 71659755237) (q := 3) (e := 1) (k := 23886585079)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 0) : False := by
  simp only [cb17, cb0] at h
  exact not_sum_two_sq (m := 207773758226) (q := 23) (e := 1) (k := 9033641662)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 1) : False := by
  simp only [cb17, cb1] at h
  exact not_sum_two_sq (m := 207773758225) (q := 11) (e := 1) (k := 18888523475)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 2) : False := by
  simp only [cb17, cb2] at h
  exact not_sum_two_sq (m := 207773758221) (q := 3) (e := 1) (k := 69257919407)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 3) : False := by
  simp only [cb17, cb3] at h
  exact not_sum_two_sq (m := 207773758207) (q := 31) (e := 1) (k := 6702379297)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 4) : False := by
  simp only [cb17, cb4] at h
  exact not_sum_two_sq (m := 207773758157) (q := 7) (e := 1) (k := 29681965451)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 5) : False := by
  simp only [cb17, cb5] at h
  exact not_sum_two_sq (m := 207773757975) (q := 3) (e := 1) (k := 69257919325)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 6) : False := by
  simp only [cb17, cb6] at h
  exact not_sum_two_sq (m := 207773757303) (q := 3) (e := 1) (k := 69257919101)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 7) : False := by
  simp only [cb17, cb7] at h
  exact not_sum_two_sq (m := 207773754795) (q := 292283) (e := 1) (k := 710865)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 8) : False := by
  simp only [cb17, cb8] at h
  exact not_sum_two_sq (m := 207773745357) (q := 3) (e := 1) (k := 69257915119)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 9) : False := by
  simp only [cb17, cb9] at h
  exact not_sum_two_sq (m := 207773709607) (q := 199) (e := 1) (k := 1044088993)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 10) : False := by
  simp only [cb17, cb10] at h
  exact not_sum_two_sq (m := 207773573471) (q := 823) (e := 1) (k := 252458777)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 11) : False := by
  simp only [cb17, cb11] at h
  exact not_sum_two_sq (m := 207773052795) (q := 7) (e := 1) (k := 29681864685)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 12) : False := by
  simp only [cb17, cb12] at h
  exact not_sum_two_sq (m := 207771054071) (q := 7) (e := 1) (k := 29681579153)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 13) : False := by
  simp only [cb17, cb13] at h
  exact not_sum_two_sq (m := 207763357627) (q := 199) (e := 1) (k := 1044036973)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 14) : False := by
  simp only [cb17, cb14] at h
  exact not_sum_two_sq (m := 207733641627) (q := 3) (e := 1) (k := 69244547209)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 15) : False := by
  simp only [cb17, cb15] at h
  exact not_sum_two_sq (m := 207618640707) (q := 3) (e := 1) (k := 69206213569)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 16) : False := by
  simp only [cb17, cb16] at h
  exact not_sum_two_sq (m := 207172677837) (q := 3) (e := 1) (k := 69057559279)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 17) : False := by
  simp only [cb17] at h
  exact not_sum_two_sq (m := 205440152007) (q := 3) (e := 1) (k := 68480050669)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 18) : False := by
  simp only [cb17, cb18] at h
  exact not_sum_two_sq (m := 198698622927) (q := 3) (e := 1) (k := 66232874309)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 19) : False := by
  simp only [cb17, cb19] at h
  exact not_sum_two_sq (m := 172428494427) (q := 7) (e := 1) (k := 24632642061)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_17_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 17 + Nat.centralBinom 20) : False := by
  simp only [cb17, cb20] at h
  exact not_sum_two_sq (m := 69927229407) (q := 3) (e := 1) (k := 23309076469)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 0) : False := by
  simp only [cb18, cb0] at h
  exact not_sum_two_sq (m := 201032229146) (q := 23) (e := 1) (k := 8740531702)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 1) : False := by
  simp only [cb18, cb1] at h
  exact not_sum_two_sq (m := 201032229145) (q := 11) (e := 1) (k := 18275657195)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 2) : False := by
  simp only [cb18, cb2] at h
  exact not_sum_two_sq (m := 201032229141) (q := 179) (e := 1) (k := 1123085079)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 3) : False := by
  simp only [cb18, cb3] at h
  exact not_sum_two_sq (m := 201032229127) (q := 31) (e := 1) (k := 6484910617)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 4) : False := by
  simp only [cb18, cb4] at h
  exact not_sum_two_sq (m := 201032229077) (q := 23) (e := 1) (k := 8740531699)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 5) : False := by
  simp only [cb18, cb5] at h
  exact not_sum_two_sq (m := 201032228895) (q := 3) (e := 1) (k := 67010742965)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 6) : False := by
  simp only [cb18, cb6] at h
  exact not_sum_two_sq (m := 201032228223) (q := 22336914247) (e := 1) (k := 9)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 7) : False := by
  simp only [cb18, cb7] at h
  exact not_sum_two_sq (m := 201032225715) (q := 3) (e := 1) (k := 67010741905)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 8) : False := by
  simp only [cb18, cb8] at h
  exact not_sum_two_sq (m := 201032216277) (q := 3) (e := 1) (k := 67010738759)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 9) : False := by
  simp only [cb18, cb9] at h
  exact not_sum_two_sq (m := 201032180527) (q := 43) (e := 1) (k := 4675166989)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 10) : False := by
  simp only [cb18, cb10] at h
  exact not_sum_two_sq (m := 201032044391) (q := 2072495303) (e := 1) (k := 97)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 11) : False := by
  simp only [cb18, cb11] at h
  exact not_sum_two_sq (m := 201031523715) (q := 3) (e := 1) (k := 67010507905)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 12) : False := by
  simp only [cb18, cb12] at h
  exact not_sum_two_sq (m := 201029524991) (q := 201029524991) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 13) : False := by
  simp only [cb18, cb13] at h
  exact not_sum_two_sq (m := 201021828547) (q := 3539) (e := 1) (k := 56801873)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 14) : False := by
  simp only [cb18, cb14] at h
  exact not_sum_two_sq (m := 200992112547) (q := 3) (e := 1) (k := 66997370849)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 15) : False := by
  simp only [cb18, cb15] at h
  exact not_sum_two_sq (m := 200877111627) (q := 3) (e := 1) (k := 66959037209)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 16) : False := by
  simp only [cb18, cb16] at h
  exact not_sum_two_sq (m := 200431148757) (q := 3) (e := 1) (k := 66810382919)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 17) : False := by
  simp only [cb18, cb17] at h
  exact not_sum_two_sq (m := 198698622927) (q := 3) (e := 1) (k := 66232874309)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 18) : False := by
  simp only [cb18] at h
  exact not_sum_two_sq (m := 191957093847) (q := 7247) (e := 1) (k := 26487801)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 19) : False := by
  simp only [cb18, cb19] at h
  exact not_sum_two_sq (m := 165686965347) (q := 3) (e := 1) (k := 55228988449)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_18_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 18 + Nat.centralBinom 20) : False := by
  simp only [cb18, cb20] at h
  exact not_sum_two_sq (m := 63185700327) (q := 3) (e := 1) (k := 21061900109)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 0) : False := by
  simp only [cb19, cb0] at h
  exact not_sum_two_sq (m := 174762100646) (q := 7) (e := 1) (k := 24966014378)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 1) : False := by
  simp only [cb19, cb1] at h
  exact not_sum_two_sq (m := 174762100645) (q := 11) (e := 1) (k := 15887463695)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 2) : False := by
  simp only [cb19, cb2] at h
  exact not_sum_two_sq (m := 174762100641) (q := 3) (e := 1) (k := 58254033547)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 3) : False := by
  simp only [cb19, cb3] at h
  exact not_sum_two_sq (m := 174762100627) (q := 31) (e := 1) (k := 5637487117)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 4) : False := by
  simp only [cb19, cb4] at h
  exact not_sum_two_sq (m := 174762100577) (q := 23) (e := 1) (k := 7598352199)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 5) : False := by
  simp only [cb19, cb5] at h
  exact not_sum_two_sq (m := 174762100395) (q := 431511359) (e := 1) (k := 405)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 6) : False := by
  simp only [cb19, cb6] at h
  exact not_sum_two_sq (m := 174762099723) (q := 3) (e := 1) (k := 58254033241)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 7) : False := by
  simp only [cb19, cb7] at h
  exact not_sum_two_sq (m := 174762097215) (q := 3) (e := 1) (k := 58254032405)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 8) : False := by
  simp only [cb19, cb8] at h
  exact not_sum_two_sq (m := 174762087777) (q := 7699) (e := 1) (k := 22699323)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 9) : False := by
  simp only [cb19, cb9] at h
  exact not_sum_two_sq (m := 174762052027) (q := 179) (e := 1) (k := 976324313)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 10) : False := by
  simp only [cb19, cb10] at h
  exact not_sum_two_sq (m := 174761915891) (q := 174761915891) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 11) : False := by
  simp only [cb19, cb11] at h
  exact not_sum_two_sq (m := 174761395215) (q := 3) (e := 1) (k := 58253798405)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 12) : False := by
  simp only [cb19, cb12] at h
  exact not_sum_two_sq (m := 174759396491) (q := 443) (e := 1) (k := 394490737)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 13) : False := by
  simp only [cb19, cb13] at h
  exact not_sum_two_sq (m := 174751700047) (q := 174751700047) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 14) : False := by
  simp only [cb19, cb14] at h
  exact not_sum_two_sq (m := 174721984047) (q := 214531) (e := 1) (k := 814437)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 15) : False := by
  simp only [cb19, cb15] at h
  exact not_sum_two_sq (m := 174606983127) (q := 22223111) (e := 1) (k := 7857)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 16) : False := by
  simp only [cb19, cb16] at h
  exact not_sum_two_sq (m := 174161020257) (q := 7) (e := 1) (k := 24880145751)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 17) : False := by
  simp only [cb19, cb17] at h
  exact not_sum_two_sq (m := 172428494427) (q := 7) (e := 1) (k := 24632642061)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 18) : False := by
  simp only [cb19, cb18] at h
  exact not_sum_two_sq (m := 165686965347) (q := 3) (e := 1) (k := 55228988449)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 19) : False := by
  simp only [cb19] at h
  exact not_sum_two_sq (m := 139416836847) (q := 3) (e := 1) (k := 46472278949)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_19_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 19 + Nat.centralBinom 20) : False := by
  simp only [cb19, cb20] at h
  exact not_sum_two_sq (m := 36915571827) (q := 3) (e := 3) (k := 1367243401)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_0 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 0) : False := by
  simp only [cb20, cb0] at h
  exact not_sum_two_sq (m := 72260835626) (q := 7) (e := 1) (k := 10322976518)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_1 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 1) : False := by
  simp only [cb20, cb1] at h
  exact not_sum_two_sq (m := 72260835625) (q := 11) (e := 1) (k := 6569166875)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_2 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 2) : False := by
  simp only [cb20, cb2] at h
  exact not_sum_two_sq (m := 72260835621) (q := 3) (e := 1) (k := 24086945207)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_3 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 3) : False := by
  simp only [cb20, cb3] at h
  exact not_sum_two_sq (m := 72260835607) (q := 31) (e := 1) (k := 2330994697)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_4 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 4) : False := by
  simp only [cb20, cb4] at h
  exact not_sum_two_sq (m := 72260835557) (q := 1511) (e := 1) (k := 47823187)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_5 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 5) : False := by
  simp only [cb20, cb5] at h
  exact not_sum_two_sq (m := 72260835375) (q := 3) (e := 1) (k := 24086945125)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_6 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 6) : False := by
  simp only [cb20, cb6] at h
  exact not_sum_two_sq (m := 72260834703) (q := 3) (e := 1) (k := 24086944901)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_7 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 7) : False := by
  simp only [cb20, cb7] at h
  exact not_sum_two_sq (m := 72260832195) (q := 1605796271) (e := 1) (k := 45)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_8 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 8) : False := by
  simp only [cb20, cb8] at h
  exact not_sum_two_sq (m := 72260822757) (q := 3) (e := 1) (k := 24086940919)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_9 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 9) : False := by
  simp only [cb20, cb9] at h
  exact not_sum_two_sq (m := 72260787007) (q := 72260787007) (e := 1) (k := 1)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_10 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 10) : False := by
  simp only [cb20, cb10] at h
  exact not_sum_two_sq (m := 72260650871) (q := 1363408507) (e := 1) (k := 53)
    (Nat.prime_def_minFac.mpr ⟨by norm_num, by native_decide⟩) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_11 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 11) : False := by
  simp only [cb20, cb11] at h
  exact not_sum_two_sq (m := 72260130195) (q := 11) (e := 1) (k := 6569102745)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_12 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 12) : False := by
  simp only [cb20, cb12] at h
  exact not_sum_two_sq (m := 72258131471) (q := 103) (e := 1) (k := 701535257)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_13 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 13) : False := by
  simp only [cb20, cb13] at h
  exact not_sum_two_sq (m := 72250435027) (q := 83) (e := 1) (k := 870487169)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_14 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 14) : False := by
  simp only [cb20, cb14] at h
  exact not_sum_two_sq (m := 72220719027) (q := 3) (e := 1) (k := 24073573009)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_15 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 15) : False := by
  simp only [cb20, cb15] at h
  exact not_sum_two_sq (m := 72105718107) (q := 3) (e := 1) (k := 24035239369)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_16 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 16) : False := by
  simp only [cb20, cb16] at h
  exact not_sum_two_sq (m := 71659755237) (q := 3) (e := 1) (k := 23886585079)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_17 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 17) : False := by
  simp only [cb20, cb17] at h
  exact not_sum_two_sq (m := 69927229407) (q := 3) (e := 1) (k := 23309076469)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_18 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 18) : False := by
  simp only [cb20, cb18] at h
  exact not_sum_two_sq (m := 63185700327) (q := 3) (e := 1) (k := 21061900109)
    (by norm_num) (by norm_num) ⟨0, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_19 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 19) : False := by
  simp only [cb20, cb19] at h
  exact not_sum_two_sq (m := 36915571827) (q := 3) (e := 3) (k := 1367243401)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num) ⟨a, b, by linarith⟩

theorem case_20_20 (a b : ℕ) (h : 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom 20 + Nat.centralBinom 20) : False := by
  simp only [cb20] at h
  linarith [Nat.zero_le (a ^ 2), Nat.zero_le (b ^ 2)]

theorem le20 (x : ℕ) (hx : x ≤ 20) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 := by omega

/-- **Main theorem.** 210107364447 is not a sum of two squares and two central binomial coefficients. -/
theorem counterexample :
    ¬ ∃ a b c d : ℕ, 210107364447 = a ^ 2 + b ^ 2 + Nat.centralBinom c + Nat.centralBinom d := by
  rintro ⟨a, b, c, d, h⟩
  have hc : c ≤ 20 := by
    by_contra hc
    have h1 := cb_mono (show 21 ≤ c by omega)
    rw [cb21] at h1
    linarith [Nat.zero_le (a ^ 2), Nat.zero_le (b ^ 2), Nat.zero_le (Nat.centralBinom d)]
  have hd : d ≤ 20 := by
    by_contra hd
    have h1 := cb_mono (show 21 ≤ d by omega)
    rw [cb21] at h1
    linarith [Nat.zero_le (a ^ 2), Nat.zero_le (b ^ 2), Nat.zero_le (Nat.centralBinom c)]
  rcases le20 c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_0_0 a b h
    · exact case_0_1 a b h
    · exact case_0_2 a b h
    · exact case_0_3 a b h
    · exact case_0_4 a b h
    · exact case_0_5 a b h
    · exact case_0_6 a b h
    · exact case_0_7 a b h
    · exact case_0_8 a b h
    · exact case_0_9 a b h
    · exact case_0_10 a b h
    · exact case_0_11 a b h
    · exact case_0_12 a b h
    · exact case_0_13 a b h
    · exact case_0_14 a b h
    · exact case_0_15 a b h
    · exact case_0_16 a b h
    · exact case_0_17 a b h
    · exact case_0_18 a b h
    · exact case_0_19 a b h
    · exact case_0_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_1_0 a b h
    · exact case_1_1 a b h
    · exact case_1_2 a b h
    · exact case_1_3 a b h
    · exact case_1_4 a b h
    · exact case_1_5 a b h
    · exact case_1_6 a b h
    · exact case_1_7 a b h
    · exact case_1_8 a b h
    · exact case_1_9 a b h
    · exact case_1_10 a b h
    · exact case_1_11 a b h
    · exact case_1_12 a b h
    · exact case_1_13 a b h
    · exact case_1_14 a b h
    · exact case_1_15 a b h
    · exact case_1_16 a b h
    · exact case_1_17 a b h
    · exact case_1_18 a b h
    · exact case_1_19 a b h
    · exact case_1_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_2_0 a b h
    · exact case_2_1 a b h
    · exact case_2_2 a b h
    · exact case_2_3 a b h
    · exact case_2_4 a b h
    · exact case_2_5 a b h
    · exact case_2_6 a b h
    · exact case_2_7 a b h
    · exact case_2_8 a b h
    · exact case_2_9 a b h
    · exact case_2_10 a b h
    · exact case_2_11 a b h
    · exact case_2_12 a b h
    · exact case_2_13 a b h
    · exact case_2_14 a b h
    · exact case_2_15 a b h
    · exact case_2_16 a b h
    · exact case_2_17 a b h
    · exact case_2_18 a b h
    · exact case_2_19 a b h
    · exact case_2_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_3_0 a b h
    · exact case_3_1 a b h
    · exact case_3_2 a b h
    · exact case_3_3 a b h
    · exact case_3_4 a b h
    · exact case_3_5 a b h
    · exact case_3_6 a b h
    · exact case_3_7 a b h
    · exact case_3_8 a b h
    · exact case_3_9 a b h
    · exact case_3_10 a b h
    · exact case_3_11 a b h
    · exact case_3_12 a b h
    · exact case_3_13 a b h
    · exact case_3_14 a b h
    · exact case_3_15 a b h
    · exact case_3_16 a b h
    · exact case_3_17 a b h
    · exact case_3_18 a b h
    · exact case_3_19 a b h
    · exact case_3_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_4_0 a b h
    · exact case_4_1 a b h
    · exact case_4_2 a b h
    · exact case_4_3 a b h
    · exact case_4_4 a b h
    · exact case_4_5 a b h
    · exact case_4_6 a b h
    · exact case_4_7 a b h
    · exact case_4_8 a b h
    · exact case_4_9 a b h
    · exact case_4_10 a b h
    · exact case_4_11 a b h
    · exact case_4_12 a b h
    · exact case_4_13 a b h
    · exact case_4_14 a b h
    · exact case_4_15 a b h
    · exact case_4_16 a b h
    · exact case_4_17 a b h
    · exact case_4_18 a b h
    · exact case_4_19 a b h
    · exact case_4_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_5_0 a b h
    · exact case_5_1 a b h
    · exact case_5_2 a b h
    · exact case_5_3 a b h
    · exact case_5_4 a b h
    · exact case_5_5 a b h
    · exact case_5_6 a b h
    · exact case_5_7 a b h
    · exact case_5_8 a b h
    · exact case_5_9 a b h
    · exact case_5_10 a b h
    · exact case_5_11 a b h
    · exact case_5_12 a b h
    · exact case_5_13 a b h
    · exact case_5_14 a b h
    · exact case_5_15 a b h
    · exact case_5_16 a b h
    · exact case_5_17 a b h
    · exact case_5_18 a b h
    · exact case_5_19 a b h
    · exact case_5_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_6_0 a b h
    · exact case_6_1 a b h
    · exact case_6_2 a b h
    · exact case_6_3 a b h
    · exact case_6_4 a b h
    · exact case_6_5 a b h
    · exact case_6_6 a b h
    · exact case_6_7 a b h
    · exact case_6_8 a b h
    · exact case_6_9 a b h
    · exact case_6_10 a b h
    · exact case_6_11 a b h
    · exact case_6_12 a b h
    · exact case_6_13 a b h
    · exact case_6_14 a b h
    · exact case_6_15 a b h
    · exact case_6_16 a b h
    · exact case_6_17 a b h
    · exact case_6_18 a b h
    · exact case_6_19 a b h
    · exact case_6_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_7_0 a b h
    · exact case_7_1 a b h
    · exact case_7_2 a b h
    · exact case_7_3 a b h
    · exact case_7_4 a b h
    · exact case_7_5 a b h
    · exact case_7_6 a b h
    · exact case_7_7 a b h
    · exact case_7_8 a b h
    · exact case_7_9 a b h
    · exact case_7_10 a b h
    · exact case_7_11 a b h
    · exact case_7_12 a b h
    · exact case_7_13 a b h
    · exact case_7_14 a b h
    · exact case_7_15 a b h
    · exact case_7_16 a b h
    · exact case_7_17 a b h
    · exact case_7_18 a b h
    · exact case_7_19 a b h
    · exact case_7_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_8_0 a b h
    · exact case_8_1 a b h
    · exact case_8_2 a b h
    · exact case_8_3 a b h
    · exact case_8_4 a b h
    · exact case_8_5 a b h
    · exact case_8_6 a b h
    · exact case_8_7 a b h
    · exact case_8_8 a b h
    · exact case_8_9 a b h
    · exact case_8_10 a b h
    · exact case_8_11 a b h
    · exact case_8_12 a b h
    · exact case_8_13 a b h
    · exact case_8_14 a b h
    · exact case_8_15 a b h
    · exact case_8_16 a b h
    · exact case_8_17 a b h
    · exact case_8_18 a b h
    · exact case_8_19 a b h
    · exact case_8_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_9_0 a b h
    · exact case_9_1 a b h
    · exact case_9_2 a b h
    · exact case_9_3 a b h
    · exact case_9_4 a b h
    · exact case_9_5 a b h
    · exact case_9_6 a b h
    · exact case_9_7 a b h
    · exact case_9_8 a b h
    · exact case_9_9 a b h
    · exact case_9_10 a b h
    · exact case_9_11 a b h
    · exact case_9_12 a b h
    · exact case_9_13 a b h
    · exact case_9_14 a b h
    · exact case_9_15 a b h
    · exact case_9_16 a b h
    · exact case_9_17 a b h
    · exact case_9_18 a b h
    · exact case_9_19 a b h
    · exact case_9_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_10_0 a b h
    · exact case_10_1 a b h
    · exact case_10_2 a b h
    · exact case_10_3 a b h
    · exact case_10_4 a b h
    · exact case_10_5 a b h
    · exact case_10_6 a b h
    · exact case_10_7 a b h
    · exact case_10_8 a b h
    · exact case_10_9 a b h
    · exact case_10_10 a b h
    · exact case_10_11 a b h
    · exact case_10_12 a b h
    · exact case_10_13 a b h
    · exact case_10_14 a b h
    · exact case_10_15 a b h
    · exact case_10_16 a b h
    · exact case_10_17 a b h
    · exact case_10_18 a b h
    · exact case_10_19 a b h
    · exact case_10_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_11_0 a b h
    · exact case_11_1 a b h
    · exact case_11_2 a b h
    · exact case_11_3 a b h
    · exact case_11_4 a b h
    · exact case_11_5 a b h
    · exact case_11_6 a b h
    · exact case_11_7 a b h
    · exact case_11_8 a b h
    · exact case_11_9 a b h
    · exact case_11_10 a b h
    · exact case_11_11 a b h
    · exact case_11_12 a b h
    · exact case_11_13 a b h
    · exact case_11_14 a b h
    · exact case_11_15 a b h
    · exact case_11_16 a b h
    · exact case_11_17 a b h
    · exact case_11_18 a b h
    · exact case_11_19 a b h
    · exact case_11_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_12_0 a b h
    · exact case_12_1 a b h
    · exact case_12_2 a b h
    · exact case_12_3 a b h
    · exact case_12_4 a b h
    · exact case_12_5 a b h
    · exact case_12_6 a b h
    · exact case_12_7 a b h
    · exact case_12_8 a b h
    · exact case_12_9 a b h
    · exact case_12_10 a b h
    · exact case_12_11 a b h
    · exact case_12_12 a b h
    · exact case_12_13 a b h
    · exact case_12_14 a b h
    · exact case_12_15 a b h
    · exact case_12_16 a b h
    · exact case_12_17 a b h
    · exact case_12_18 a b h
    · exact case_12_19 a b h
    · exact case_12_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_13_0 a b h
    · exact case_13_1 a b h
    · exact case_13_2 a b h
    · exact case_13_3 a b h
    · exact case_13_4 a b h
    · exact case_13_5 a b h
    · exact case_13_6 a b h
    · exact case_13_7 a b h
    · exact case_13_8 a b h
    · exact case_13_9 a b h
    · exact case_13_10 a b h
    · exact case_13_11 a b h
    · exact case_13_12 a b h
    · exact case_13_13 a b h
    · exact case_13_14 a b h
    · exact case_13_15 a b h
    · exact case_13_16 a b h
    · exact case_13_17 a b h
    · exact case_13_18 a b h
    · exact case_13_19 a b h
    · exact case_13_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_14_0 a b h
    · exact case_14_1 a b h
    · exact case_14_2 a b h
    · exact case_14_3 a b h
    · exact case_14_4 a b h
    · exact case_14_5 a b h
    · exact case_14_6 a b h
    · exact case_14_7 a b h
    · exact case_14_8 a b h
    · exact case_14_9 a b h
    · exact case_14_10 a b h
    · exact case_14_11 a b h
    · exact case_14_12 a b h
    · exact case_14_13 a b h
    · exact case_14_14 a b h
    · exact case_14_15 a b h
    · exact case_14_16 a b h
    · exact case_14_17 a b h
    · exact case_14_18 a b h
    · exact case_14_19 a b h
    · exact case_14_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_15_0 a b h
    · exact case_15_1 a b h
    · exact case_15_2 a b h
    · exact case_15_3 a b h
    · exact case_15_4 a b h
    · exact case_15_5 a b h
    · exact case_15_6 a b h
    · exact case_15_7 a b h
    · exact case_15_8 a b h
    · exact case_15_9 a b h
    · exact case_15_10 a b h
    · exact case_15_11 a b h
    · exact case_15_12 a b h
    · exact case_15_13 a b h
    · exact case_15_14 a b h
    · exact case_15_15 a b h
    · exact case_15_16 a b h
    · exact case_15_17 a b h
    · exact case_15_18 a b h
    · exact case_15_19 a b h
    · exact case_15_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_16_0 a b h
    · exact case_16_1 a b h
    · exact case_16_2 a b h
    · exact case_16_3 a b h
    · exact case_16_4 a b h
    · exact case_16_5 a b h
    · exact case_16_6 a b h
    · exact case_16_7 a b h
    · exact case_16_8 a b h
    · exact case_16_9 a b h
    · exact case_16_10 a b h
    · exact case_16_11 a b h
    · exact case_16_12 a b h
    · exact case_16_13 a b h
    · exact case_16_14 a b h
    · exact case_16_15 a b h
    · exact case_16_16 a b h
    · exact case_16_17 a b h
    · exact case_16_18 a b h
    · exact case_16_19 a b h
    · exact case_16_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_17_0 a b h
    · exact case_17_1 a b h
    · exact case_17_2 a b h
    · exact case_17_3 a b h
    · exact case_17_4 a b h
    · exact case_17_5 a b h
    · exact case_17_6 a b h
    · exact case_17_7 a b h
    · exact case_17_8 a b h
    · exact case_17_9 a b h
    · exact case_17_10 a b h
    · exact case_17_11 a b h
    · exact case_17_12 a b h
    · exact case_17_13 a b h
    · exact case_17_14 a b h
    · exact case_17_15 a b h
    · exact case_17_16 a b h
    · exact case_17_17 a b h
    · exact case_17_18 a b h
    · exact case_17_19 a b h
    · exact case_17_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_18_0 a b h
    · exact case_18_1 a b h
    · exact case_18_2 a b h
    · exact case_18_3 a b h
    · exact case_18_4 a b h
    · exact case_18_5 a b h
    · exact case_18_6 a b h
    · exact case_18_7 a b h
    · exact case_18_8 a b h
    · exact case_18_9 a b h
    · exact case_18_10 a b h
    · exact case_18_11 a b h
    · exact case_18_12 a b h
    · exact case_18_13 a b h
    · exact case_18_14 a b h
    · exact case_18_15 a b h
    · exact case_18_16 a b h
    · exact case_18_17 a b h
    · exact case_18_18 a b h
    · exact case_18_19 a b h
    · exact case_18_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_19_0 a b h
    · exact case_19_1 a b h
    · exact case_19_2 a b h
    · exact case_19_3 a b h
    · exact case_19_4 a b h
    · exact case_19_5 a b h
    · exact case_19_6 a b h
    · exact case_19_7 a b h
    · exact case_19_8 a b h
    · exact case_19_9 a b h
    · exact case_19_10 a b h
    · exact case_19_11 a b h
    · exact case_19_12 a b h
    · exact case_19_13 a b h
    · exact case_19_14 a b h
    · exact case_19_15 a b h
    · exact case_19_16 a b h
    · exact case_19_17 a b h
    · exact case_19_18 a b h
    · exact case_19_19 a b h
    · exact case_19_20 a b h
  · rcases le20 d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_20_0 a b h
    · exact case_20_1 a b h
    · exact case_20_2 a b h
    · exact case_20_3 a b h
    · exact case_20_4 a b h
    · exact case_20_5 a b h
    · exact case_20_6 a b h
    · exact case_20_7 a b h
    · exact case_20_8 a b h
    · exact case_20_9 a b h
    · exact case_20_10 a b h
    · exact case_20_11 a b h
    · exact case_20_12 a b h
    · exact case_20_13 a b h
    · exact case_20_14 a b h
    · exact case_20_15 a b h
    · exact case_20_16 a b h
    · exact case_20_17 a b h
    · exact case_20_18 a b h
    · exact case_20_19 a b h
    · exact case_20_20 a b h

/-- Sun's conjecture (OEIS A303540), stated with binomial coefficients, is false. -/
theorem conjecture_false :
    ¬ ∀ n : ℕ, 1 < n → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + (2 * c).choose c + (2 * d).choose d := by
  intro hall
  obtain ⟨a, b, c, d, hn⟩ := hall 210107364447 (by norm_num)
  exact counterexample ⟨a, b, c, d, by simpa [Nat.centralBinom_eq_two_mul_choose] using hn⟩

end A303540
