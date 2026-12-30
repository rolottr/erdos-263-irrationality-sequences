import Mathlib

open Filter Topology Finset

namespace Erdos263

private lemma chain {f : ℕ → ℕ} {N : ℕ} (h : ∀ i ≥ N, f i ∣ f (i+1))
    {i j : ℕ} (hi : N ≤ i) (hij : i ≤ j) : f i ∣ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k hk ih => exact dvd_trans ih (h k (hi.trans hk))

/-- Once a numerator and denominator stay coprime, the successive multipliers
supply arbitrarily long blocks forbidden to every subsequent numerator. -/
private lemma forbidden {u v b : ℕ → ℕ} {N : ℕ}
    (hb : ∀ n ≥ N, 1 < b n)
    (hu : ∀ n ≥ N, u (n+1) + v n = b n * u n)
    (hv : ∀ n ≥ N, v (n+1) = b n * v n)
    (hc : ∀ n ≥ N, (u n).Coprime (v n)) (d : ℕ) :
    ∃ k ≥ N, ∃ x : ℕ, ∀ n ≥ k, ∀ i < d, ¬ u n + i ≡ x [MOD v k] := by
  have hdiv : ∀ n ≥ N, v n ∣ v (n+1) := by
    intro n hn
    rw [hv n hn]
    exact dvd_mul_left _ _
  induction d with
  | zero => exact ⟨N, le_rfl, 0, by intros; omega⟩
  | succ d ih =>
    obtain ⟨k, hk, x, hx⟩ := ih
    have hcop : (v k).Coprime (b k) := by
      let g := Nat.gcd (v k) (b k)
      have gv : g ∣ v k := Nat.gcd_dvd_left _ _
      have gb : g ∣ b k := Nat.gcd_dvd_right _ _
      have gu : g ∣ u (k+1) := by
        rw [Nat.dvd_add_iff_left gv, hu k hk]
        exact dvd_mul_of_dvd_left gb _
      have gw : g ∣ v (k+1) := by
        rw [hv k hk]
        exact dvd_mul_of_dvd_left gb _
      exact ((hc (k+1) (by omega)).of_dvd_left gu).eq_one_of_dvd gw
    obtain ⟨y, hyx, hyd⟩ := Nat.chineseRemainder hcop x d
    refine ⟨k+1, by omega, y, ?_⟩
    intro n hn i hi he
    by_cases h : i < d
    · exact hx n (by omega) i h ((he.of_dvd (hdiv k hk)).trans hyx)
    have hbk : b k ∣ v (k+1) := by rw [hv k hk]; exact dvd_mul_right _ _
    have hvn := dvd_trans hbk (chain hdiv (by omega : N ≤ k+1) hn)
    have hu0 : b k ∣ u n := by
      have hid : i = d := by omega
      subst i
      rw [← Nat.modEq_zero_iff_dvd]
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl d)
      rw [zero_add]
      exact (he.of_dvd hbk).trans hyd
    exact (hb k hk).ne' (((hc n (by omega)).of_dvd_left hu0).eq_one_of_dvd hvn)

private lemma primitive_bound {u v b : ℕ → ℕ} {N d : ℕ}
    (hb : ∀ n ≥ N, 1 < b n) (hp : ∀ n ≥ N, 0 < v n)
    (hu : ∀ n ≥ N, u (n+1) + v n = b n * u n)
    (hv : ∀ n ≥ N, v (n+1) = b n * v n)
    (hc : ∀ n ≥ N, (u n).Coprime (v n))
    (hj : ∀ n ≥ N, u (n+1) ≤ u n + d) :
    ∃ C : ℕ, ∀ᶠ n in atTop, u n ≤ C := by
  obtain ⟨k, hk, x, hx⟩ := forbidden hb hu hv hc (d+1)
  let C := x + (u k + d + 1) * v k
  have hC : C ≡ x [MOD v k] := by
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (v k) (u k + d + 1))).add_left x
  refine ⟨C, eventually_atTop.2 ⟨k, fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base =>
    have := Nat.le_mul_of_pos_right (u k + d + 1) (hp k hk)
    unfold C
    omega
  | succ n hn ih =>
    have hstep := hj n (hk.trans hn)
    by_contra h
    apply hx n hn (C-u n) (by omega)
    rw [Nat.add_sub_of_le ih]
    exact hC

/-- Bounded upward increments force bounded scaled numerators. No limit on
the size of downward increments is assumed. -/
theorem bounded_numerators {U V b : ℕ → ℕ} {d : ℕ}
    (hb : ∀ᶠ n in atTop, 1 < b n)
    (p : ∀ n, 0 < U n) (q : ∀ n, 0 < V n)
    (hu : ∀ n, U (n+1) + V n = b n * U n)
    (hv : ∀ n, V (n+1) = b n * V n)
    (hj : ∀ᶠ n in atTop, U (n+1) ≤ U n + d) :
    ∃ C : ℕ, ∀ᶠ n in atTop, U n ≤ C := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.and hj)
  let G := fun n => Nat.gcd (U n) (V n)
  have gp (n) : 0 < G n := Nat.gcd_pos_of_pos_left _ (p n)
  have gc (n) (_ : 0 ≤ n) : G n ∣ G (n+1) := by
    apply Nat.dvd_gcd
    · rw [Nat.dvd_add_iff_left (show G n ∣ V n from Nat.gcd_dvd_right _ _), hu]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    · rw [hv]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  by_cases big : ∃ k ≥ N, d < G k
  · obtain ⟨k, hk, hbig⟩ := big
    have hd (n) (hn : k ≤ n) : G k ∣ U n :=
      dvd_trans (chain gc (Nat.zero_le k) hn) (Nat.gcd_dvd_left _ _)
    refine ⟨U k, eventually_atTop.2 ⟨k, fun n hn => ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h := (hN n (hk.trans hn)).2
      by_contra h'
      have := Nat.le_of_dvd (show 0 < U (n+1) - U n by omega)
        (Nat.dvd_sub (hd _ (by omega : k ≤ n+1)) (hd _ hn))
      omega
  push Not at big
  let S := fun g => ∃ k ≥ N, G k = g
  let g := Nat.findGreatest S d
  obtain ⟨K, hK, he⟩ := Nat.findGreatest_spec (P := S) (big N le_rfl) ⟨N, le_rfl, rfl⟩
  have hG (n) (hn : K ≤ n) : G n = g := by
    apply le_antisymm (Nat.le_findGreatest (P := S) (big n (hK.trans hn)) ⟨n, hK.trans hn, rfl⟩)
    exact he ▸ Nat.le_of_dvd (gp n) (chain gc (Nat.zero_le K) hn)
  have hg : 0 < g := by rw [← hG K le_rfl]; exact gp K
  let u := fun n => U n / g
  let v := fun n => V n / g
  have eu (n) (hn : K ≤ n) : u n * g = U n := by
    apply Nat.div_mul_cancel
    rw [← hG n hn]
    exact Nat.gcd_dvd_left _ _
  have ev (n) (hn : K ≤ n) : v n * g = V n := by
    apply Nat.div_mul_cancel
    rw [← hG n hn]
    exact Nat.gcd_dvd_right _ _
  have hc (n) (hn : K ≤ n) : (u n).Coprime (v n) := by
    unfold u v
    rw [← hG n hn]
    exact Nat.coprime_div_gcd_div_gcd (gp n)
  have hp (n) (hn : K ≤ n) : 0 < v n := by
    have h := q n
    rw [← ev n hn] at h
    exact Nat.pos_of_mul_pos_right h
  have h1 (n) (hn : K ≤ n) : u (n+1) + v n = b n * u n := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [add_mul, eu _ (by omega : K ≤ n+1), ev _ hn, mul_assoc, eu _ hn, hu]
  have h2 (n) (hn : K ≤ n) : v (n+1) = b n * v n := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [ev _ (by omega : K ≤ n+1), mul_assoc, ev _ hn, hv]
  have h3 (n) (hn : K ≤ n) : u (n+1) ≤ u n + d := by
    apply le_of_mul_le_mul_right _ hg
    rw [eu _ (by omega : K ≤ n+1), add_mul, eu _ hn]
    exact le_trans (hN n (hK.trans hn)).2 (Nat.add_le_add_left (Nat.le_mul_of_pos_right d hg) _)
  obtain ⟨C, hC⟩ := primitive_bound (fun n hn => (hN n (hK.trans hn)).1) hp h1 h2 hc h3
  refine ⟨C*g, ?_⟩
  filter_upwards [hC, eventually_ge_atTop K] with n hn hn'
  rw [← eu n hn']
  exact Nat.mul_le_mul_right g hn

def A (n : ℕ) : ℕ := 2 ^ 2 ^ n

private lemma Apos (n : ℕ) : 0 < (A n : ℝ) := by unfold A; positivity

private lemma Asq (n : ℕ) : (A (n+1) : ℝ) = (A n : ℝ)^2 := by
  unfold A
  rw [pow_succ (2 : ℕ) n, pow_mul]
  push_cast
  rfl

theorem Amono : StrictMono A :=
  fun _ _ h => pow_lt_pow_right₀ (by decide) (pow_lt_pow_right₀ (by decide) h)

private lemma Atop : Tendsto (fun n => (A n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_iff.mpr Amono.tendsto_atTop

variable {b : ℕ → ℕ}

private lemma growth (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1)) :
    Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) ∧
    Tendsto (fun n => (b n : ℝ)) atTop atTop ∧
    Tendsto (fun n => (b n : ℝ)^2 / b (n+1)) atTop (𝓝 1) := by
  have h : Tendsto (fun n => (b n : ℝ) / A n) atTop (𝓝 1) := by
    simpa using ht.inv₀ (by norm_num)
  refine ⟨h, ?_, ?_⟩
  · apply tendsto_atTop_mono' atTop _ (Atop.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [h.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with n hn
    exact ((lt_div_iff₀ (Apos n)).mp hn).le
  · have hs : Tendsto (fun n => (A (n+1) : ℝ) / b (n+1)) atTop (𝓝 1) :=
      ht.comp (tendsto_add_atTop_nat 1)
    have hlim := (h.pow 2).mul hs
    rw [one_pow, one_mul] at hlim
    apply hlim.congr'
    filter_upwards with n
    rw [Asq, div_pow]
    have := Apos n
    have := hb (n+1)
    field_simp

private lemma tail_bounds
    (hbig : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    (hr : Tendsto (fun n => (b n : ℝ)^2 / b (n+1)) atTop (𝓝 1)) :
    Summable (fun n => 1 / (b n : ℝ)) ∧
    ∀ᶠ n in atTop, (∑' j, 1 / (b (j+n) : ℝ)) ≤ 1 / ((b n : ℝ)-2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hbig.eventually (eventually_ge_atTop 4)).and
      (hr.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))))
  have hstep (n) (hn : N ≤ n) :
      1 / (b n : ℝ) + 1 / ((b (n+1) : ℝ)-2) ≤ 1 / ((b n : ℝ)-2) := by
    have hx : (4:ℝ) ≤ b n := (hN n hn).1
    have hy : (4:ℝ) ≤ b (n+1) := (hN (n+1) (by omega)).1
    have hs := (div_lt_iff₀ (show (0:ℝ) < b (n+1) by linarith)).mp (hN n hn).2
    have h1 : (0:ℝ) < b n := by linarith
    have h2 : (0:ℝ) < (b n : ℝ)-2 := by linarith
    have h3 : (0:ℝ) < (b (n+1) : ℝ)-2 := by linarith
    field_simp
    nlinarith
  have hfin (n) (hn : N ≤ n) (k : ℕ) :
      (∑ j ∈ range k, 1 / (b (j+n) : ℝ)) ≤ 1 / ((b n : ℝ)-2) := by
    have H : (∑ j ∈ range k, 1 / (b (j+n) : ℝ)) + 1 / ((b (k+n) : ℝ)-2)
        ≤ 1 / ((b n : ℝ)-2) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, Nat.succ_add, add_assoc]
        exact le_trans (add_le_add_right (hstep (k+n) (by omega)) _) ih
    have hkn : (4:ℝ) ≤ b (k+n) := (hN (k+n) (by omega)).1
    exact le_trans (le_add_of_nonneg_right (by apply one_div_nonneg.mpr; linarith)) H
  refine ⟨(summable_nat_add_iff N).mp (summable_of_sum_range_le (by intros; positivity)
    (hfin N le_rfl)), ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Real.tsum_le_of_sum_range_le (by intros; positivity) (hfin n hn)

noncomputable def tail (b : ℕ → ℕ) (n : ℕ) := ∑' j, 1 / (b (j+n) : ℝ)

private lemma tail_eq (hs : Summable (fun n => 1 / (b n : ℝ))) (n : ℕ) :
    tail b n = 1 / (b n : ℝ) + tail b (n+1) := by
  unfold tail
  rw [((summable_nat_add_iff n).mpr hs).tsum_eq_zero_add]
  simp only [zero_add, Nat.add_right_comm _ 1, Nat.add_assoc]

private lemma tail_pos (hb : ∀ n, 0 < b n)
    (hs : Summable (fun n => 1 / (b n : ℝ))) (n : ℕ) : 0 < tail b n := by
  apply ((summable_nat_add_iff n).mpr hs).tsum_pos (by intros; positivity) 0
  exact one_div_pos.mpr (by exact_mod_cast hb _)

def V (b : ℕ → ℕ) (q n : ℕ) := q * ∏ j ∈ range n, b j

private lemma Vsucc (q n : ℕ) : V b q (n+1) = b n * V b q n := by
  unfold V
  rw [prod_range_succ]
  ring

private lemma Vpos (hb : ∀ n, 0 < b n) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    0 < V b q n := Nat.mul_pos hq (prod_pos (fun i _ => hb i))

private lemma scaled_step (hb : ∀ n, 0 < b n)
    (hs : Summable (fun n => 1 / (b n : ℝ))) (q n : ℕ) :
    (V b q (n+1) : ℝ) * tail b (n+1) + V b q n =
      (b n : ℝ) * ((V b q n : ℝ) * tail b n) := by
  rw [Vsucc, Nat.cast_mul, tail_eq hs n]
  have h : (0:ℝ) < b n := by exact_mod_cast hb n
  field_simp
  ring

private lemma scaled (hb : ∀ n, 0 < b n) (hs : Summable (fun n => 1 / (b n : ℝ)))
    (r : ℚ) (hr : (r : ℝ) = ∑' n, 1 / (b n : ℝ)) :
    ∃ U : ℕ → ℕ, (∀ n, (U n : ℝ) = (V b r.den n : ℝ) * tail b n) ∧
      (∀ n, 0 < U n) ∧ (∀ n, U (n+1) + V b r.den n = b n * U n) := by
  have pos (n) : 0 < (V b r.den n : ℝ) * tail b n :=
    mul_pos (by exact_mod_cast Vpos hb r.den_pos n) (tail_pos hb hs n)
  have ex (n : ℕ) : ∃ t : ℕ, (t : ℝ) = (V b r.den n : ℝ) * tail b n := by
    induction n with
    | zero =>
      have h : (r.num : ℝ) = (V b r.den 0 : ℝ) * tail b 0 := by
        simp only [V, range_zero, prod_empty, mul_one, tail, add_zero, ← hr]
        rw [Rat.cast_def]
        have := r.den_pos
        field_simp
      have hp : (0:ℝ) < r.num := h.symm ▸ pos 0
      refine ⟨r.num.toNat, ?_⟩
      rw [← h]
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ r.num by exact_mod_cast hp.le)
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      have hz := scaled_step hb hs r.den n
      rw [← ht] at hz
      have hle : V b r.den n ≤ b n * t := by
        have hreal : (V b r.den n : ℝ) ≤ (b n : ℝ) * t := by linarith [pos (n+1)]
        exact_mod_cast hreal
      refine ⟨b n * t - V b r.den n, ?_⟩
      rw [Nat.cast_sub hle, Nat.cast_mul]
      linarith
  choose U he using ex
  refine ⟨U, he, fun n => ?_, fun n => ?_⟩
  · have h := pos n
    rw [← he] at h
    exact_mod_cast h
  · have h := scaled_step hb hs r.den n
    rw [← he, ← he] at h
    exact_mod_cast h

noncomputable def H (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (∏ j ∈ range n, (b j : ℝ)) / b n

private lemma Hnext (hb : ∀ n, 0 < b n) (n : ℕ) :
    H b (n+1) = H b n * ((b n : ℝ)^2 / b (n+1)) := by
  unfold H
  rw [prod_range_succ]
  have := hb n
  have := hb (n+1)
  field_simp

private lemma jump_bound {q : ℕ} {U : ℕ → ℕ}
    (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (he : ∀ n, (U n : ℝ) = (V b q n : ℝ) * tail b n) :
    ∀ᶠ n in atTop, (U (n+1) : ℝ) - U n ≤ (q : ℝ) * (H b (n+1) - H b n) ∧
      (q : ℝ) * H b n ≤ U n := by
  obtain ⟨_, hbig, hlim⟩ := growth hb ht
  obtain ⟨hs, htail⟩ := tail_bounds hbig hlim
  have hshift := (tendsto_add_atTop_nat 1).eventually htail
  filter_upwards [hbig.eventually (eventually_ge_atTop 4),
    hlim.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)), hshift] with n hx hy hr
  have hp : (0:ℝ) < b (n+1) := by exact_mod_cast hb _
  have hx' : (0:ℝ) < b n := by linarith
  have hxy : 2 * (b n : ℝ) ≤ b (n+1) := by
    have := (div_lt_iff₀ hp).mp hy
    nlinarith
  have h2 : (0:ℝ) < (b (n+1) : ℝ)-2 := by linarith
  have hcomp : ((b n : ℝ)-1) * tail b (n+1) ≤ (b n : ℝ) / b (n+1) := by
    refine le_trans (mul_le_mul_of_nonneg_left (show tail b (n+1) ≤
      1 / ((b (n+1) : ℝ)-2) from hr) (by linarith : 0 ≤ (b n : ℝ)-1)) ?_
    field_simp
    linarith
  have hv : (0:ℝ) ≤ V b q n := by positivity
  have e1 : (q : ℝ) * H b n = (V b q n : ℝ) / b n := by
    simp [V, H, mul_div_assoc]
  have e2 : (q : ℝ) * H b (n+1) = (V b q n : ℝ) * ((b n : ℝ) / b (n+1)) := by
    simp [V, H, prod_range_succ, mul_assoc, mul_div_assoc]
  rw [mul_sub, e1, e2, he, he, Vsucc, Nat.cast_mul, tail_eq hs n]
  simp only [div_eq_mul_inv] at hcomp ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hcomp hv]
  · linarith only [mul_nonneg hv (tail_pos hb hs (n+1)).le]

private lemma no_decrease {f : ℕ → ℝ} {a : ℝ} {N : ℕ}
    (ht : Tendsto f atTop (𝓝 a)) (h : f N ≤ a)
    (hs : ∀ n ≥ N, f n ≤ a → f (n+1) < f n) : False := by
  have h1 := hs N le_rfl h
  have h2 : ∀ᶠ n in atTop, f n ≤ f (N+1) := by
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact le_trans (hs k (by omega) (ih.trans (h1.le.trans h))).le ih
  exact (h1.trans_le h).not_ge (le_of_tendsto ht h2)

/-- An integral Sylvester tail cannot track the fixed integer squaring orbit.
On the lower side b/A drops, on the upper side (b-1)/A grows. -/
theorem no_sylvester (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (hs : ∀ᶠ n in atTop, (b (n+1) : ℝ) = (b n : ℝ)^2 - b n + 1) : False := by
  obtain ⟨hl, hbig, _⟩ := growth hb ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.and (hbig.eventually (eventually_gt_atTop 1)))
  by_cases h : b N ≤ A N
  · apply no_decrease (N := N) hl ((div_le_iff₀ (Apos N)).mpr (by rw [one_mul]; exact_mod_cast h))
    intro n hn hle
    have hba := (div_le_iff₀ (Apos n)).mp hle
    rw [Asq, (hN n hn).1]
    have ha := Apos n
    have hx := (hN n hn).2
    field_simp
    nlinarith
  · have hl' : Tendsto (fun n => -(((b n : ℝ)-1) / A n)) atTop (𝓝 (-1)) := by
      have hh := (hl.sub Atop.inv_tendsto_atTop).neg
      simpa only [Pi.inv_apply, sub_div, one_div, sub_zero] using hh
    apply no_decrease (N := N) hl'
    · apply neg_le_neg
      rw [le_div_iff₀ (Apos N), one_mul, le_sub_iff_add_le]
      exact_mod_cast Nat.lt_of_not_ge h
    intro n hn hle
    have hba := (le_div_iff₀ (Apos n)).mp (neg_le_neg_iff.mp hle)
    rw [Asq, (hN n hn).1, neg_lt_neg_iff]
    have ha := Apos n
    have hx := (hN n hn).2
    field_simp
    nlinarith

private lemma eventually_stable {U : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, U (n+1) ≤ U n) :
    ∃ c : ℕ, ∀ᶠ n in atTop, U n = c := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have ex : ∃ t, ∃ n ≥ N, U n = t := ⟨U N, N, le_rfl, rfl⟩
  obtain ⟨k, hk, hval⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, eventually_atTop.2 ⟨k, fun n hn => ?_⟩⟩
  refine le_antisymm ?_ (Nat.find_min' ex ⟨n, hk.trans hn, rfl⟩)
  induction n, hn using Nat.le_induction with
  | base => exact hval.le
  | succ n hn ih => exact le_trans (hN n (hk.trans hn)) ih

private lemma not_stable {U : ℕ → ℕ} {q : ℕ}
    (hb : ∀ n, 0 < b n) (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (p : ∀ n, 0 < U n)
    (hu : ∀ n, U (n+1) + V b q n = b n * U n)
    (h : ∀ᶠ n in atTop, U (n+1) ≤ U n) : False := by
  obtain ⟨c, hc⟩ := eventually_stable h
  have e : ∀ᶠ n in atTop, c + V b q n = b n * c := by
    filter_upwards [hc, (tendsto_add_atTop_nat 1).eventually hc] with n hn hn'
    simpa only [hn, hn'] using hu n
  apply no_sylvester hb ht
  filter_upwards [hc, e, (tendsto_add_atTop_nat 1).eventually e] with n hnc hn hn'
  rw [Vsucc] at hn'
  have cp : 0 < c := hnc ▸ p n
  have hnat : b (n+1) * c + b n * c = (b n)^2 * c + c := by
    nlinarith only [hn', congrArg (fun x => b n * x) hn]
  have hreal : (b (n+1) : ℝ) * c + b n * c = (b n : ℝ)^2 * c + c := by
    exact_mod_cast hnat
  apply mul_right_cancel₀ (show (c : ℝ) ≠ 0 by positivity)
  linarith

/-- Partial result for Erdős 263(i). The normalized product H may diverge,
provided that its upward increments are eventually bounded. -/
theorem irrational_of_bounded_jumps (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (hj : ∃ K : ℝ, ∀ᶠ n in atTop, H b (n+1) - H b n ≤ K) :
    Irrational (∑' n, 1 / (b n : ℝ)) := by
  rintro ⟨r, hr⟩
  obtain ⟨_, hbig, hlim⟩ := growth hb ht
  obtain ⟨hs, _⟩ := tail_bounds hbig hlim
  obtain ⟨U, he, hp, hu⟩ := scaled hb hs r hr
  have hjump := jump_bound hb ht he
  obtain ⟨K, hK⟩ := hj
  obtain ⟨d, hd⟩ := exists_nat_gt ((r.den : ℝ) * K)
  have hstep : ∀ᶠ n in atTop, U (n+1) ≤ U n + d := by
    filter_upwards [hjump, hK] with n hn hk
    have hl := hn.1.trans (mul_le_mul_of_nonneg_left hk (by positivity))
    have h : (U (n+1) : ℝ) ≤ U n + (d : ℝ) := by linarith
    exact_mod_cast h
  have hlarge : ∀ᶠ n in atTop, 1 < b n := by
    filter_upwards [hbig.eventually (eventually_gt_atTop 1)] with n hn
    exact_mod_cast hn
  obtain ⟨C, hC⟩ := bounded_numerators hlarge hp (Vpos hb r.den_pos) hu (Vsucc r.den) hstep
  have hsmall : Tendsto (fun n => (C : ℝ) * ((b n : ℝ)^2 / b (n+1) - 1)) atTop (𝓝 0) := by
    simpa using (hlim.sub (tendsto_const_nhds (x := (1:ℝ)))).const_mul (C : ℝ)
  apply not_stable hb ht hp hu
  filter_upwards [hjump, hC, hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with n hn hc hlt
  have hnon : 0 ≤ (r.den : ℝ) * H b n := by unfold H; positivity
  have hup := hn.2.trans (show (U n : ℝ) ≤ C by exact_mod_cast hc)
  have hlt' : (r.den : ℝ) * (H b (n+1) - H b n) < 1 := by
    rw [Hnext hb]
    by_cases h : 0 ≤ (b n : ℝ)^2 / b (n+1) - 1
    · linarith only [mul_le_mul_of_nonneg_right hup h, hlt]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hnon (le_of_not_ge h)]
  have h : (U (n+1) : ℝ) < U n + (1:ℝ) := by linarith [hn.1]
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

private lemma window_bound {t x y C : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C)
    (hx : 1/2 ≤ x) (hy : 1/2 ≤ y)
    (hx' : x ≤ 1 + 1/t) (hy' : 1 - C/(t+1) ≤ y) :
    x / y - 1 / x ≤ (4*(3+C)) / t := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx2 : x ≤ 2 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) ht]
  have hxy : 1/4 ≤ x*y := by nlinarith
  have hxx : x^2 - 1 ≤ 3/t := by
    have := mul_le_mul_of_nonneg_right (show x-1 ≤ 1/t by linarith)
      (show 0 ≤ x+1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show x+1 ≤ 3 by linarith) (one_div_pos.mpr ht0).le
    rw [div_eq_mul_inv (3:ℝ)]
    simp only [one_div] at this h2
    nlinarith
  have hyy : 1-y ≤ C / t := by
    linarith [div_le_div_of_nonneg_left hC ht0 (show t ≤ t+1 by linarith)]
  have he : x/y - 1/x = (x^2-y)/(x*y) := by field_simp
  rw [he, div_le_iff₀ (by positivity : 0 < x*y)]
  calc
    x^2 - y ≤ 3/t + C/t := by linarith
    _ = 4*(3+C)/t * (1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy (by positivity)

/-- The errors can oscillate arbitrarily inside this asymmetric harmonic window. -/
theorem irrational_of_window (hb : ∀ n, 0 < b n) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ᶠ (n : ℕ) in atTop, 1 - C / ((n : ℝ)+1) ≤ (b n : ℝ) / A n ∧
      (b n : ℝ) / A n ≤ 1 + 1 / ((n : ℝ)+1)) :
    Irrational (∑' n, 1 / (b n : ℝ)) := by
  let x := fun n => (b n : ℝ) / A n
  let D := fun n => (∏ j ∈ range n, (b j : ℝ)) / A n
  have hx (n) : 0 < x n := div_pos (by exact_mod_cast hb n) (Apos n)
  have hd (n) : 0 ≤ D n := by unfold D; positivity
  have hrec (n) : D (n+1) = D n * x n := by
    unfold D x
    rw [prod_range_succ, Asq, sq, div_mul_div_comm]
  have he (n) : H b n = D n / x n := by
    unfold H D x
    have := Apos n
    have := hb n
    field_simp
  have ht : Tendsto x atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ =>
        1 - C / ((n : ℝ)+1)) (h := fun n : ℕ => 1 + 1 / ((n : ℝ)+1))
      ?_ ?_ (hw.mono fun _ h => h.1) (hw.mono fun _ h => h.2)
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1:ℝ))).sub (h1.const_mul C)
    · simpa using (tendsto_const_nhds (x := (1:ℝ))).add h1
  apply irrational_of_bounded_jumps hb
  · simpa [x] using ht.inv₀ (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hw
  have hD (n) (hn : N ≤ n) : D n ≤ D N * ((n : ℝ)+1) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_mul_of_one_le_right (hd N) (by simp)
    | succ k hk ih =>
      rw [hrec, Nat.cast_succ]
      calc
        D k * x k ≤ D N * ((k : ℝ)+1) * (1 + 1/((k : ℝ)+1)) :=
          mul_le_mul ih (hN k hk).2 (hx k).le (by have := hd N; positivity)
        _ = _ := by field_simp
  refine ⟨D N * (4*(3+C)), ?_⟩
  have hevt := ht.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  filter_upwards [eventually_ge_atTop N, hevt, (tendsto_add_atTop_nat 1).eventually hevt]
    with n hn h1 h2
  have hNext := (hN (n+1) (by omega)).1
  rw [Nat.cast_add, Nat.cast_one] at hNext
  have h := window_bound (t := (n : ℝ)+1) (by simp) hC h1.le h2.le (hN n hn).2 hNext
  rw [he, he, hrec, mul_div_assoc]
  calc
    D n * (x n / x (n+1)) - D n / x n = D n * (x n / x (n+1) - 1/x n) := by ring
    _ ≤ D n * (4*(3+C) / ((n : ℝ)+1)) := mul_le_mul_of_nonneg_left h (hd n)
    _ ≤ D N * ((n : ℝ)+1) * (4*(3+C) / ((n : ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (hD n hn) (by positivity)
    _ = _ := by field_simp

private lemma rounding_error {U : ℕ → ℕ} {f : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, (U (n+1) : ℝ) - U n ≤ f (n+1) - f n ∧ f n ≤ U n) :
    ∀ᶠ n in atTop, f (n+1) - f n < ((U (n+1) : ℝ) - U n) + 1/2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let e := fun n => (U n : ℝ) - f n
  have ha : Antitone (fun n => e (n+N)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [Nat.succ_add]
    unfold e
    linarith only [(hN (n+N) (by omega)).1]
  have hl : BddBelow (Set.range (fun n => e (n+N))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sub_nonneg.mpr (hN (n+N) (by omega)).2
  have he := (tendsto_add_atTop_iff_nat (f := e) N).mp (tendsto_atTop_ciInf ha hl)
  have he' : Tendsto (fun n => e n - e (n+1)) atTop (𝓝 0) := by
    simpa using he.sub ((tendsto_add_atTop_iff_nat 1).mpr he)
  filter_upwards [he'.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  unfold e at hn
  linarith

noncomputable def jump (b : ℕ → ℕ) (n : ℕ) : ℝ := H b (n+1) - H b n

/-- Sufficient even for unbounded upward jumps. At each sufficiently late
index the current jump exceeds some previous jump by at most ε. -/
theorem irrational_of_small_records (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ j < n, jump b n ≤ jump b j + ε) :
    Irrational (∑' n, 1 / (b n : ℝ)) := by
  rintro ⟨r, hr⟩
  obtain ⟨_, hbig, hlim⟩ := growth hb ht
  obtain ⟨hs, _⟩ := tail_bounds hbig hlim
  obtain ⟨U, he, _, _⟩ := scaled hb hs r hr
  have h := jump_bound hb ht he
  let q : ℝ := r.den
  have hq : 0 < q := by unfold q; exact_mod_cast r.den_pos
  have h' : ∀ᶠ n in atTop, q * jump b n < ((U (n+1) : ℝ) - U n) + 1/2 := by
    have hh := rounding_error (U := U) (f := fun n => q * H b n)
      (by simpa only [mul_sub] using h)
    simpa only [jump, mul_sub] using hh
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (h'.and (hw ((1/2)/q) (by positivity))))
  obtain ⟨B, hB⟩ := ((Set.finite_Iio N).image (fun j => q * jump b j)).bddAbove
  have hbnd (n) (hn : N ≤ n) : (U (n+1) : ℝ) - U n ≤ B + 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨⟨h0,_⟩, _, j, hj, hj'⟩ := hN n hn
      have hh : (U (n+1) : ℝ) - U n ≤ q * jump b j + 1/2 := by
        calc
          _ ≤ q * jump b n := h0
          _ ≤ q * (jump b j + 1/2/q) := mul_le_mul_of_nonneg_left hj' hq.le
          _ = _ := by field_simp
      by_cases hjn : N ≤ j
      · have hlt : (U (n+1) : ℝ) + U j < (U (j+1) : ℝ) + U n + 1 := by
          linarith only [hh, (hN j hjn).2.1]
        have hle : U (n+1) + U j ≤ U (j+1) + U n :=
          Nat.le_of_lt_succ (by exact_mod_cast hlt)
        have hle' : (U (n+1) : ℝ) + U j ≤ (U (j+1) : ℝ) + U n := by exact_mod_cast hle
        linarith only [hle', ih j hj hjn]
      · have hbj : q * jump b j ≤ B := hB ⟨j, Nat.lt_of_not_ge hjn, rfl⟩
        linarith
  apply irrational_of_bounded_jumps hb ht _ ⟨r, hr⟩
  refine ⟨(B+2)/q, ?_⟩
  filter_upwards [eventually_ge_atTop N, h'] with n hn hn'
  change jump b n ≤ _
  rw [le_div_iff₀ hq, mul_comm]
  linarith only [hbnd n hn, hn']

theorem irrational_of_second_difference (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, H b (n+2) - 2*H b (n+1) + H b n ≤ ε) :
    Irrational (∑' n, 1 / (b n : ℝ)) := by
  apply irrational_of_small_records hb ht
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hw ε hε)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨k, Nat.lt_succ_self k, ?_⟩
    unfold jump
    linarith only [hN k (by omega)]

theorem base_irrational : Irrational (∑' n, 1 / (A n : ℝ)) := by
  apply irrational_of_window (b := A) (by intro n; unfold A; positivity) 0 le_rfl
  filter_upwards with n
  rw [div_self (Apos n).ne', zero_div, sub_zero]
  exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩

example : A 0 = 2 ∧ A 1 = 4 ∧ A 2 = 16 := by decide


private lemma divides_later {U : ℕ → ℕ} {q n M : ℕ}
    (hu : ∀ i, U (i+1) + V b q i = b i * U i) (h : V b q n ∣ M * U n)
    (j : ℕ) (hj : n ≤ j) : V b q n ∣ M * U j := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have hd : V b q n ∣ V b q k :=
      chain (N := 0) (f := V b q) (by intro i _; rw [Vsucc]; exact dvd_mul_left _ _)
        (Nat.zero_le n) hk
    rw [Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd M), ← mul_add, hu, mul_left_comm]
    exact dvd_mul_of_dvd_right ih _

private lemma first_rise {U : ℕ → ℕ} {q : ℕ}
    (hb : ∀ n, 0 < b n) (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (p : ∀ n, 0 < U n) (hq : 0 < q)
    (hu : ∀ n, U (n+1) + V b q n = b n * U n)
    (he : ∀ n, (U n : ℝ) = (V b q n : ℝ) * tail b n) :
    ∀ᶠ n in atTop, ∃ j ≥ n, ∀ M : ℕ, 0 < M → V b q n ∣ M * U n →
      1 ≤ ((M : ℝ) * tail b n) * ((b j : ℝ)^2 / b (j+1) - 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (jump_bound hb ht he)
  filter_upwards [eventually_ge_atTop N] with n hn
  have ex : ∃ j ≥ n, U j < U (j+1) := by
    by_contra! h
    exact not_stable hb ht p hu (eventually_atTop.2 ⟨n, h⟩)
  let j := Nat.find ex
  have hnj : n ≤ j := (Nat.find_spec ex).1
  have hr : U j < U (j+1) := (Nat.find_spec ex).2
  have hw (k : ℕ) (hk : n ≤ k) (hkj : k ≤ j) : U k ≤ U n := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hno : ¬ U k < U (k+1) := fun h => Nat.find_min ex hkj ⟨hk, h⟩
      exact (le_of_not_gt hno).trans (ih (by omega))
  have hl := (hN j (hn.trans hnj)).1
  rw [Hnext hb] at hl
  have hpos : (0:ℝ) < (U (j+1) : ℝ) - U j := sub_pos.mpr (by exact_mod_cast hr)
  have hz : 0 ≤ (q : ℝ) * H b j := by unfold H; positivity
  have hx : 0 < (b j : ℝ)^2 / b (j+1) - 1 := by
    by_contra! h
    linarith only [mul_nonpos_of_nonneg_of_nonpos hz h, hl, hpos]
  have hmax := (hN j (hn.trans hnj)).2.trans
    (show (U j : ℝ) ≤ U n by exact_mod_cast hw j hnj le_rfl)
  have hjump : (U (j+1) : ℝ) - U j ≤ (U n : ℝ) * ((b j : ℝ)^2 / b (j+1) - 1) := by
    linarith only [hl, mul_le_mul_of_nonneg_right hmax hx.le]
  refine ⟨j, hnj, ?_⟩
  intro M hM hd
  have hdiv := Nat.dvd_sub (divides_later hu hd (j+1) (by omega)) (divides_later hu hd j hnj)
  rw [← Nat.mul_sub] at hdiv
  have hle := Nat.le_of_dvd (Nat.mul_pos hM (Nat.sub_pos_of_lt hr)) hdiv
  have hreal : (V b q n : ℝ) ≤ (M : ℝ) * ((U (j+1) : ℝ) - U j) := by
    rw [← Nat.cast_sub hr.le]
    exact_mod_cast hle
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < V b q n by exact_mod_cast Vpos hb hq n)
  rw [he n] at hjump
  linarith only [hreal, mul_le_mul_of_nonneg_left hjump (Nat.cast_nonneg (α := ℝ) M)]

/-- A rational sum forces a future growth deviation of at least the reciprocal
of the reduced tail numerator, at every sufficiently large starting index. -/
theorem rational_forces_spikes (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (r : ℚ) (hr : (r : ℝ) = ∑' n, 1 / (b n : ℝ)) :
    ∀ᶠ n in atTop, ∃ j ≥ n, ∀ u v : ℕ, 0 < v → (u : ℝ) = v * tail b n →
      1 ≤ (u : ℝ) * ((b j : ℝ)^2 / b (j+1) - 1) := by
  obtain ⟨_, hbig, hlim⟩ := growth hb ht
  obtain ⟨hs, _⟩ := tail_bounds hbig hlim
  obtain ⟨U, he, hp, hu⟩ := scaled hb hs r hr
  filter_upwards [first_rise hb ht hp r.den_pos hu he] with n hn
  obtain ⟨j, hj, hj'⟩ := hn
  refine ⟨j, hj, ?_⟩
  intro u v hv huv
  have hd : v * U n = V b r.den n * u := by
    have hh : (v : ℝ) * U n = (V b r.den n : ℝ) * u := by rw [he, huv]; ring
    exact_mod_cast hh
  rw [huv]
  exact hj' v hv ⟨u, hd⟩

private lemma prefix_dvd {U : ℕ → ℕ} {q D : ℕ}
    (hu : ∀ n, U (n+1) + V b q n = b n * U n)
    (n : ℕ) (hd : ∀ i < n, b i ∣ D) : V b q n ∣ q * D * U n := by
  induction n with
  | zero => simp [V, mul_assoc]
  | succ n ih =>
    have hd' : b n ∣ q * D := dvd_mul_of_dvd_right (hd n (Nat.lt_succ_self n)) _
    rw [Vsucc, Nat.dvd_add_iff_left (Nat.mul_dvd_mul hd' (dvd_refl (V b q n))),
      ← mul_add, hu, mul_left_comm (q * D)]
    exact Nat.mul_dvd_mul_left _ (ih (fun i hi => hd i (by omega)))

/-- D can be any positive common multiple of the prefix, including its lcm.
The bound is required only on an infinite subsequence of starting indices. -/
theorem irrational_of_prefix_envelope (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (hw : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ D : ℕ, 0 < D ∧ (∀ i < n, b i ∣ D) ∧
      ∀ j ≥ n, (D : ℝ) / ((b n : ℝ)-2) * ((b j : ℝ)^2 / b (j+1) - 1) ≤ ε) :
    Irrational (∑' n, 1 / (b n : ℝ)) := by
  rintro ⟨r, hr⟩
  obtain ⟨_, hbig, hlim⟩ := growth hb ht
  obtain ⟨hs, htail⟩ := tail_bounds hbig hlim
  obtain ⟨U, he, hp, hu⟩ := scaled hb hs r hr
  have hq : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨n, ⟨D, hd, hc, hctrl⟩, hn, htl⟩ := ((hw ((1/2)/r.den) (by positivity)).and_eventually
    ((first_rise hb ht hp r.den_pos hu he).and htail)).exists
  obtain ⟨j, hj, hj'⟩ := hn
  have h := hj' (r.den * D) (Nat.mul_pos r.den_pos hd) (prefix_dvd hu n hc)
  rw [Nat.cast_mul] at h
  have hpos : 0 < (b j : ℝ)^2 / b (j+1) - 1 := by
    by_contra! hneg
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity : 0 ≤ (r.den : ℝ) * D) (tail_pos hb hs n).le) hneg]
  have htl' : tail b n ≤ 1 / ((b n : ℝ)-2) := htl
  have hup := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htl'
    (by positivity : 0 ≤ (r.den : ℝ) * D)) hpos.le
  have hl := (le_div_iff₀ hq).mp (hctrl j hj)
  simp only [div_eq_mul_inv] at h hup hl
  linarith only [h, hup, hl]


/-- This covers reduced representations as well as unreduced ones. -/
theorem rational_forces_numerators_to_infinity (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1))
    (r : ℚ) (hr : (r : ℝ) = ∑' n, 1 / (b n : ℝ)) (K : ℕ) :
    ∀ᶠ n in atTop, ∀ u v : ℕ, 0 < v → (u : ℝ) = v * tail b n → K < u := by
  obtain ⟨_, _, hlim⟩ := growth hb ht
  have hh : Tendsto (fun j => (K : ℝ) * ((b j : ℝ)^2 / b (j+1) - 1)) atTop (𝓝 0) := by
    simpa using (hlim.sub (tendsto_const_nhds (x := (1:ℝ)))).const_mul (K : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hh.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  filter_upwards [rational_forces_spikes hb ht r hr, eventually_ge_atTop N] with n hn hn'
  obtain ⟨j, hj, hj'⟩ := hn
  intro u v hv he
  have h := hj' u v hv he
  have hx : 0 < (b j : ℝ)^2 / b (j+1) - 1 := by
    by_contra! hneg
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) u) hneg]
  by_contra! hk
  have hl := mul_le_mul_of_nonneg_right (show (u : ℝ) ≤ K by exact_mod_cast hk) hx.le
  exact (hN j (hn'.trans hj)).not_ge (h.trans hl)

end Erdos263
