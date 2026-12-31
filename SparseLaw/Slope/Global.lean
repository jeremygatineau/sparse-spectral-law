module

public import SparseLaw.Slope.Box
public import SparseLaw.Slope.Chain
public import SparseLaw.MessageLaw.Ratio
public import SparseLaw.Slope.Local
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Uniform Lipschitz estimates by chaining at positive width -/

namespace SparseLaw.Slope
open MessageLaw Filter
open scoped NNReal

namespace Box
variable {d : ℝ≥0} {l u : ℝ} (B : Box d l u)

/-- Choose one comparison factor for both legs of the path. -/
private lemma factor :
    ∃ a : ℝ, 1 < a ∧ a ≤ 2 ∧ ∀ᶠ n : ℕ in atTop,
      12*(1+B.M)*(a-1+1/(n:ℝ)) ≤ B.r := by
  let K := 12*(1+B.M)
  have hp : 0 < K := by dsimp [K]; linarith [B.hM]
  let s := min 1 (B.r/2/K)
  have hs : 0 < s := lt_min zero_lt_one (div_pos (half_pos B.hr) hp)
  have h1 : s ≤ 1 := min_le_left _ _
  have h2 : s*K ≤ B.r/2 := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨1+s, by linarith, by linarith, ?_⟩
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hs] with n hn
  change K*(1+s-1+1/(n:ℝ)) ≤ B.r
  linarith only [h2, mul_le_mul_of_nonneg_left hn hp.le]

/-- The mesh may depend on the widths, but the Lipschitz constant does not. -/
theorem global_lip :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {q t v w : ℝ}, q ∈ Set.Icc l u → t ∈ Set.Icc l u →
      v ∈ Set.Ioc 0 B.v₀ → w ∈ Set.Ioc 0 B.v₀ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, disc (law d n q v) (law d n t w) ≤ C*(|q-t| + |v-w|) + ε := by
  obtain ⟨C,hC,lip⟩ := B.local_lip
  obtain ⟨a,ha,hb,small⟩ := B.factor
  refine ⟨C,hC,?_⟩
  intro q t v w hq ht hv hw ε he
  have price := Set.uIcc_subset_Icc hq ht
  have width (x : ℝ) (hx : x ∈ Set.uIcc v w) : x ∈ Set.Ioc 0 B.v₀ :=
    ⟨(lt_min hv.1 hw.1).trans_le hx.1, hx.2.trans (max_le hv.2 hw.2)⟩
  have first : ∀ᶠ n : ℕ in atTop,
      disc (law d n q v) (law d n t v) ≤ C*|q-t| + ε/2 := by
    refine disc_chain (fun x n => law d n x v)
      (mul_pos (sub_pos.mpr ha) (pow_pos hv.1 2)) ?_ _ (half_pos he)
    filter_upwards [eventually_ge_atTop B.n₀, small] with n hn hs
    intro x hx y hy hxy
    have xp := B.lp.trans_le (price hx).1
    have yp := B.lp.trans_le (price hy).1
    suffices h : disc (law d n x v) (law d n y v) ≤ B.r by
      simpa only [sub_self, abs_zero, add_zero] using lip hn (price hx) (price hy) hv hv h
    obtain ⟨X,ex⟩ := law_eq B.dp xp hv.1 (B.np hn)
    obtain ⟨Y,ey⟩ := law_eq B.dp yp hv.1 (B.np hn)
    rw [ex,ey]
    exact (rounded_price B.hd xp yp hv.1 ha.le hb hxy X Y
      (B.estimate hn (price hx) hv (B.slots hn v hv.1) rfl rfl xp).1
      (B.estimate hn (price hy) hv (B.slots hn v hv.1) rfl rfl yp).1 (B.np hn)).trans hs
  have second : ∀ᶠ n : ℕ in atTop,
      disc (law d n t v) (law d n t w) ≤ C*|v-w| + ε/2 := by
    refine disc_chain (fun x n => law d n t x)
      (mul_pos (sub_pos.mpr ha) (lt_min hv.1 hw.1)) ?_ _ (half_pos he)
    filter_upwards [eventually_ge_atTop B.n₀, small] with n hn hs
    intro x hx y hy hxy
    have tp := B.lp.trans_le ht.1
    have vx := width x hx
    have vy := width y hy
    suffices h : disc (law d n t x) (law d n t y) ≤ B.r by
      simpa only [sub_self, abs_zero, zero_add] using lip hn ht ht vx vy h
    obtain ⟨X,ex⟩ := law_eq B.dp tp vx.1 (B.np hn)
    obtain ⟨Y,ey⟩ := law_eq B.dp tp vy.1 (B.np hn)
    have bound := abs_le.mp hxy
    have xy : x ≤ a*y := by
      linarith only [bound.2, mul_le_mul_of_nonneg_left hy.1 (sub_nonneg.mpr ha.le)]
    have yx : y ≤ a*x := by
      linarith only [bound.1, mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ha.le)]
    rw [ex,ey]
    exact (rounded_ratio B.hd tp vx.1 vy.1 ha.le hb xy yx X Y
      (B.estimate hn ht vx (B.slots hn x vx.1) rfl rfl tp).1
      (B.estimate hn ht vy (B.slots hn y vy.1) rfl rfl tp).1 (B.np hn)).trans hs
  filter_upwards [first,second] with n h₁ h₂
  refine (disc_triangle _ (law d n t v) _).trans ((add_le_add h₁ h₂).trans ?_)
  exact le_of_eq (by ring)

theorem mean_lip :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {q t v w : ℝ}, q ∈ Set.Icc l u → t ∈ Set.Icc l u →
      v ∈ Set.Ioc 0 B.v₀ → w ∈ Set.Ioc 0 B.v₀ →
      |Stationary.mean d q v - Stationary.mean d t w| ≤ C*(|q-t| + |v-w|) := by
  obtain ⟨C,hC,lip⟩ := B.global_lip
  refine ⟨C,hC,?_⟩
  intro q t v w hq ht hv hw
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,hn,hs,h⟩ := ((eventually_ge_atTop B.n₀).and
    ((tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const (half_pos (half_pos he))).and
      (lip hq ht hv hw _ (half_pos he)))).exists
  have left := (B.estimate hn hq hv (B.slots hn v hv.1) rfl rfl (B.lp.trans_le hq.1)).2.2.1
  have right := (B.estimate hn ht hw (B.slots hn w hw.1) rfl rfl (B.lp.trans_le ht.1)).2.2.1
  rw [abs_sub_comm] at left
  have mid := (mean_le_disc _ _).trans h
  refine (abs_sub_le _ ((law d n q v).E id) _).trans ?_
  refine (add_le_add left ((abs_sub_le _ ((law d n t w).E id) _).trans
    (add_le_add mid right))).trans ?_
  linarith only [hs]

end Box
end SparseLaw.Slope
