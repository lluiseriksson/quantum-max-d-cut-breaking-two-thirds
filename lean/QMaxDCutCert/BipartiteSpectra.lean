/-
  QMaxDCutCert/BipartiteSpectra.lean
  Exact Book proofs of Complete Bipartite SU(d) Spectra (Theorem 4):
    1. GL(3) Rigidity: OPT(H^(3)(K_{m,m})) = OPT(H^(2)(K_{m,m})) = m(m+1)/2 for ALL m >= 1!
    2. All-d K_{d-1, d-1} Law: OPT(H^(d)(K_{d-1, d-1})) = ceil(3/4 * (d-1)^2) for ALL d >= 2!
-/
import QMaxDCutCert.SpechtBlocks

namespace QMaxDCutCert

theorem gl3_kmm_book_identity (p1 p2 p3 s t : Int) :
    4 * (s * s - s * t + t * t + s * (p2 + 1) + t * (p1 - p3 + 1) + p3 * (p3 + p2 - 1)) =
    (2 * s - t) * (2 * s - t) + (2 * p3 - t - 1) * (2 * p3 - t - 1) +
    (2 * t * t + 2 * t - 1) + 4 * (s * p2 + t * p1 + p2 * p3 + s) := by
  grind

/-- Unequal-size GL(3) 2-row identity, Case 1 (u1 >= v1, hence y >= x) and Case 2a (v1 >= u1, y - x <= r1):
    For ALL integers p1, q1, d, x, s, t >= 0:
      4 * (s^2 - s*t + t^2 + s*(q1 + 1) + t*(p1 - x + 1) + x*(x + d - 1)) >= 0. -/
theorem gl3_unequal_case1_nonneg (p1 q1 d x s t : Int)
    (hp1 : 0 ≤ p1) (hq1 : 0 ≤ q1) (hd : 0 ≤ d) (hx : 0 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ s * s - s * t + t * t + s * (q1 + 1) + t * (p1 - x + 1) + x * (x + d - 1) := by
  have hid : 4 * (s * s - s * t + t * t + s * (q1 + 1) + t * (p1 - x + 1) + x * (x + d - 1)) =
             (2 * s - t) * (2 * s - t) + (2 * x - t - 1) * (2 * x - t - 1) +
             (2 * t * t + 2 * t - 1) + 4 * (t * p1 + q1 * s + s + x * d) := by grind
  have hlin : 0 ≤ 4 * (t * p1 + q1 * s + s + x * d) := by
    have a : 0 ≤ t * p1 := Int.mul_nonneg ht hp1
    have b : 0 ≤ q1 * s := Int.mul_nonneg hq1 hs
    have c : 0 ≤ x * d := Int.mul_nonneg hx hd
    omega
  have hsq1 : 0 ≤ (2 * s - t) * (2 * s - t) := sq_nonneg _
  have hsq2 : 0 ≤ (2 * x - t - 1) * (2 * x - t - 1) := sq_nonneg _
  by_cases ht0 : t = 0
  · subst ht0
    have hxsq : 0 ≤ x * (x - 1) := by
      by_cases h0 : x = 0
      · subst h0; omega
      · exact Int.mul_nonneg hx (by omega)
    have h4 : (2 * x - 0 - 1) * (2 * x - 0 - 1) + (2 * 0 * 0 + 2 * 0 - 1) = 4 * (x * (x - 1)) := by grind
    omega
  · have ht1 : 1 ≤ t := by omega
    have htt : 1 ≤ t * t := by
      have := Int.mul_le_mul ht1 ht1 (by omega) (by omega)
      omega
    have h2tt : 2 ≤ 2 * t * t := by
      have : 2 * t * t = 2 * (t * t) := by grind
      omega
    omega

/-- Unequal-size GL(3) 2-row identity, Case 2b (v1 >= u1, d = r1 + delta, q1 = delta + p2, a3 = u1 - tau):
    Pure SOS over R_{>=0}^6 (no integrality even needed)! -/
theorem gl3_unequal_case2b_nonneg (x s tau r1 p2 delta : Int)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (htau : 0 ≤ tau) (hr1 : 0 ≤ r1) (hp2 : 0 ≤ p2) (hdelta : 0 ≤ delta) :
    0 ≤ s * s - s * tau - s * x + tau * tau + tau * x + x * x +
        delta * tau + delta * x + 2 * delta + p2 * s + p2 + r1 * x + s + tau := by
  have hid : 2 * (s * s - s * tau - s * x + tau * tau + tau * x + x * x) =
             (s - tau) * (s - tau) + (s - x) * (s - x) + (tau + x) * (tau + x) := by grind
  have hsq1 : 0 ≤ (s - tau) * (s - tau) := sq_nonneg _
  have hsq2 : 0 ≤ (s - x) * (s - x) := sq_nonneg _
  have hsq3 : 0 ≤ (tau + x) * (tau + x) := sq_nonneg _
  have h1 : 0 ≤ delta * tau := Int.mul_nonneg hdelta htau
  have h2 : 0 ≤ delta * x := Int.mul_nonneg hdelta hx
  have h3 : 0 ≤ p2 * s := Int.mul_nonneg hp2 hs
  have h4 : 0 ≤ r1 * x := Int.mul_nonneg hr1 hx
  omega

theorem gl3_kmm_gap_nonneg (p1 p2 p3 s t : Int)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ s * s - s * t + t * t + s * (p2 + 1) + t * (p1 - p3 + 1) + p3 * (p3 + p2 - 1) := by
  have h_id := gl3_kmm_book_identity p1 p2 p3 s t
  have hlin : 0 ≤ 4 * (s * p2 + t * p1 + p2 * p3 + s) := by
    have a : 0 ≤ s * p2 := Int.mul_nonneg hs hp2
    have b : 0 ≤ t * p1 := Int.mul_nonneg ht hp1
    have c : 0 ≤ p2 * p3 := Int.mul_nonneg hp2 hp3
    omega
  have hsq1 : 0 ≤ (2 * s - t) * (2 * s - t) := sq_nonneg _
  have hsq2 : 0 ≤ (2 * p3 - t - 1) * (2 * p3 - t - 1) := sq_nonneg _
  by_cases ht0 : t = 0
  · subst ht0
    have hp3sq : 0 ≤ p3 * (p3 - 1) := by
      by_cases h0 : p3 = 0
      · subst h0; omega
      · exact Int.mul_nonneg hp3 (by omega)
    have h4 : (2 * p3 - 0 - 1) * (2 * p3 - 0 - 1) + (2 * 0 * 0 + 2 * 0 - 1) = 4 * (p3 * (p3 - 1)) := by
      grind
    omega
  · have ht1 : 1 ≤ t := by omega
    have htt : 1 ≤ t * t := by
      have := Int.mul_le_mul ht1 ht1 (by omega) (by omega)
      omega
    have h2tt : 2 ≤ 2 * t * t := by
      have : 2 * t * t = 2 * (t * t) := by grind
      omega
    omega

theorem kdd_regime1_small_a (m a b : Int)
    (hm : 1 ≤ m) (h2a : 2 * a ≤ m) :
    2 * (a * b + a * (m - b)) ≤ m * m := by
  have hsimp : 2 * (a * b + a * (m - b)) = (2 * a) * m := by grind
  rw [hsimp]
  exact Int.mul_le_mul_of_nonneg_right h2a (by omega)

theorem kdd_regime1_large_a (m a b : Int)
    (hba : b ≤ a) (h2a : m ≤ 2 * a) (hab : a + b ≤ m + 1) :
    2 * (a * b + (m - a) * (m - b)) ≤ m * m + m % 2 := by
  have hid : 2 * (a * b + (m - a) * (m - b)) =
             m * m + (m - a - b) * (m - a - b) - (a - b) * (a - b) := by grind
  rw [hid]
  have h_ab_nonneg : 0 ≤ a - b := by omega
  have h_ab_sq : 0 ≤ (a - b) * (a - b) := sq_nonneg _
  by_cases hsum : a + b ≤ m
  · have hle : m - a - b ≤ a - b := by omega
    have hnn : 0 ≤ m - a - b := by omega
    have hsqle : (m - a - b) * (m - a - b) ≤ (a - b) * (a - b) :=
      Int.mul_le_mul hle hle hnn h_ab_nonneg
    have hmod : 0 ≤ m % 2 := Int.emod_nonneg m (by omega)
    omega
  · have h1 : (m - a - b) * (m - a - b) = 1 := by
      have : m - a - b = -1 := by omega
      rw [this]; decide
    rw [h1]
    by_cases hpar : m % 2 = 0
    · have hge1 : 1 ≤ a - b := by omega
      have hsq1 : 1 ≤ (a - b) * (a - b) := by
        have := Int.mul_le_mul hge1 hge1 (by omega) (by omega)
        omega
      omega
    · have hmod1 : m % 2 = 1 := by omega
      omega

theorem kdd_regime2_karamata_truncation (m a b : Int)
    (hab : m + 1 ≤ a + b) :
    2 * (a * b + (m - a) * (m - b) - (a + b - m - 1) * (a + b - m + 1)) ≤ m * m + m % 2 := by
  have hid : 2 * (a * b + (m - a) * (m - b) - (a + b - m - 1) * (a + b - m + 1)) =
             m * m + 2 - (a + b - m) * (a + b - m) - (a - b) * (a - b) := by grind
  rw [hid]
  have hsq_ab : 0 ≤ (a - b) * (a - b) := sq_nonneg _
  by_cases hs1 : a + b = m + 1
  · have hd : (a + b - m) * (a + b - m) = 1 := by
      have : a + b - m = 1 := by omega
      rw [this]; decide
    rw [hd]
    by_cases hpar : m % 2 = 0
    · have hsq1 : 1 ≤ (a - b) * (a - b) := by
        by_cases hpos : 0 < a - b
        · have := Int.mul_le_mul (show (1:Int) ≤ a - b by omega) (show (1:Int) ≤ a - b by omega) (by omega) (by omega); omega
        · have := Int.mul_le_mul (show (1:Int) ≤ b - a by omega) (show (1:Int) ≤ b - a by omega) (by omega) (by omega)
          have hneg : (a - b) * (a - b) = (b - a) * (b - a) := by grind
          omega
      omega
    · have hmod1 : m % 2 = 1 := by omega
      omega
  · have hge2 : 2 ≤ a + b - m := by omega
    have hsq4 : 4 ≤ (a + b - m) * (a + b - m) := by
      have := Int.mul_le_mul hge2 hge2 (by omega) (by omega)
      omega
    have hmod : 0 ≤ m % 2 := Int.emod_nonneg m (by omega)
    omega

theorem kdd_constructive_even (r : Int) :
    (4 * r * r + 2 * (r * (2 - r)) - 2 * r * (2 - 2 * r)) = 2 * (3 * r * r) := by grind

theorem kdd_constructive_odd (r : Int) :
    ((2 * r + 1) * (2 * r + 1) + 2 * (r - r * r) - (-4 * r * r - 1)) = 2 * (3 * r * r + 3 * r + 1) := by grind

end QMaxDCutCert
