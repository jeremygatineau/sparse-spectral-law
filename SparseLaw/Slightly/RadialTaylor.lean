module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-! # Uniform radial polynomials, including the sides

The comparison uses only two orders beyond
the desired coefficient. The same weighted sum at x+jh and x+(j+1)h
recovers the coefficient and its first-order translate. No derivative
in the degree parameter and no uniform extension past the circle are needed.
-/
open Filter Topology Set Finset
noncomputable section
namespace SparseLaw.RadialTaylor

/-- The domain in degree and rescaled inward distance. -/
def window : Set (ℝ × ℝ) := {z | 1 ≤ z.1 ∧ 0 ≤ z.2 ∧ (z.1-1)*z.2 < 1}

def move (z : ℝ × ℝ) (h : ℝ) : ℝ × ℝ := (z.1, z.2+h)

/-- Pointwise polynomials with locally uniform errors.
The coefficients need no continuity hypothesis. -/
structure Expansions (f : ℝ × ℝ → ℝ) (t : ℝ × ℝ → ℕ → ℝ) : Prop where
  cont : ContinuousOn f window
  value : ∀ z ∈ window, t z 0 = f z
  error : ∀ z ∈ window, ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ p in 𝓝[window] z ×ˢ 𝓝 (0 : ℝ), move p.1 p.2 ∈ window →
      |f (move p.1 p.2) - ∑ k ∈ range (n+1), t p.1 k * p.2^k| ≤ C * |p.2|^(n+1)

private lemma inverse (i : ℕ) : ∃ w : ℕ → ℝ, ∀ k < i+2,
    ∑ j ∈ range (i+2), w j * (j:ℝ)^k = if i = k then 1 else 0 := by
  let V : Matrix (Fin (i+2)) (Fin (i+2)) ℝ := Matrix.vandermonde fun j => (j.val : ℝ)
  have u : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2
    fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h))
  have hi : i < i+2 := by omega
  refine ⟨fun j => if h : j < i+2 then V⁻¹ ⟨i, hi⟩ ⟨j, h⟩ else 0, fun k hk => ?_⟩
  have e := congrFun (congrFun (Matrix.nonsing_inv_mul V u) ⟨i, hi⟩) ⟨k, hk⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  rw [← Fin.sum_univ_eq_sum_range (fun j => _*(j:ℝ)^k)]
  simpa [V, Matrix.vandermonde_apply] using e

private def w (i : ℕ) := (inverse i).choose

private lemma shifted (i k : ℕ) (hk : k < i+2) (a : ℝ) :
    ∑ j ∈ range (i+2), w i j * ((j:ℝ)+a)^k = k.choose i * a^(k-i) := by
  simp only [add_pow, mul_sum]
  rw [sum_comm]
  have H (l : ℕ) (hl : l ∈ range (k+1)) :
      ∑ j ∈ range (i+2), w i j * ((j:ℝ)^l * a^(k-l) * k.choose l) =
        if i = l then (k.choose l : ℝ) * a^(k-l) else 0 := by
    rw [show (∑ j ∈ range (i+2), w i j * ((j:ℝ)^l * a^(k-l) * k.choose l)) =
        (∑ j ∈ range (i+2), w i j * (j:ℝ)^l) * a^(k-l) * k.choose l by
          simp only [sum_mul, mul_assoc]]
    have : l < i+2 := by have := mem_range.mp hl; omega
    unfold w
    rw [(inverse i).choose_spec l this]
    split <;> ring
  rw [sum_congr rfl H, sum_ite_eq]
  by_cases h : i ∈ range (k+1)
  · simp [h]
  · have : k < i := by simp only [Finset.mem_range] at h; omega
    simp [h, Nat.choose_eq_zero_of_lt this]

private lemma translated (i : ℕ) (b : ℕ → ℝ) (a h : ℝ) :
    ∑ j ∈ range (i+2), w i j * (∑ k ∈ range (i+2), b k * (((j:ℝ)+a)*h)^k) =
      (b i + (i+1:ℝ)*b (i+1)*a*h)*h^i := by
  simp only [mul_sum]
  rw [sum_comm]
  have H (k : ℕ) (hk : k ∈ range (i+2)) :
      ∑ j ∈ range (i+2), w i j * (b k * (((j:ℝ)+a)*h)^k) =
        b k * h^k * (k.choose i * a^(k-i)) := by
    rw [← shifted i k (mem_range.mp hk), mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
  rw [sum_congr rfl H, sum_range_succ, sum_range_succ,
    sum_eq_zero (fun k hk => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)])]
  simp [Nat.choose_succ_self_right, pow_succ]
  ring

private def sample (i : ℕ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (a h : ℝ) :=
  (∑ j ∈ range (i+2), w i j * f (move z (((j:ℝ)+a)*h))) / h^i

variable {f : ℝ × ℝ → ℝ} {t : ℝ × ℝ → ℕ → ℝ} {z : ℝ × ℝ}

private lemma estimate (E : Expansions f t) (hz : z ∈ window) (i : ℕ) (a : ℝ) :
    ∃ B : ℝ, ∀ᶠ p in 𝓝[window] z ×ˢ 𝓝 (0:ℝ), p.2 ≠ 0 →
      (∀ j ∈ range (i+2), move p.1 (((j:ℝ)+a)*p.2) ∈ window) →
      |sample i f p.1 a p.2 - (t p.1 i + (i+1:ℝ)*t p.1 (i+1)*a*p.2)| ≤ B * |p.2|^2 := by
  obtain ⟨C, -, hC⟩ := E.error z hz (i+1)
  refine ⟨∑ j ∈ range (i+2), |w i j| * C * |(j:ℝ)+a|^(i+2), ?_⟩
  have A : ∀ᶠ p in 𝓝[window] z ×ˢ 𝓝 (0:ℝ), ∀ j ∈ range (i+2),
      move p.1 (((j:ℝ)+a)*p.2) ∈ window →
      |f (move p.1 (((j:ℝ)+a)*p.2)) - ∑ k ∈ range (i+2), t p.1 k * (((j:ℝ)+a)*p.2)^k| ≤
        C * |((j:ℝ)+a)*p.2|^(i+2) := by
    rw [eventually_all_finset]
    intro j _
    have L : Tendsto (fun p : (ℝ × ℝ) × ℝ => (p.1, ((j:ℝ)+a)*p.2))
        (𝓝[window] z ×ˢ 𝓝 (0:ℝ)) (𝓝[window] z ×ˢ 𝓝 (0:ℝ)) :=
      tendsto_fst.prodMk (by simpa using (tendsto_snd (f := 𝓝[window] z) (g := 𝓝 (0:ℝ))).const_mul ((j:ℝ)+a))
    exact L.eventually hC
  filter_upwards [A] with p hp h0 hm
  rw [sample, div_sub' (pow_ne_zero i h0), mul_comm (p.2^i), ← translated, ← sum_sub_distrib, abs_div, abs_pow,
    div_le_iff₀ (by positivity), sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left (hp j hj (hm j hj)) (abs_nonneg _)).trans_eq ?_
  rw [abs_mul, mul_pow, pow_add]
  ring

private lemma moved {α : Type} {l : Filter α} {u : α → ℝ × ℝ} {v : α → ℝ}
    (hz : z ∈ window) (hu : Tendsto u l (𝓝[window] z)) (hv : Tendsto v l (𝓝 0))
    (hn : ∀ᶠ y in l, 0 ≤ (u y).2 + v y) :
    Tendsto (fun y => move (u y) (v y)) l (𝓝[window] z) := by
  obtain ⟨h, he⟩ := tendsto_nhdsWithin_iff.mp hu
  rw [nhds_prod_eq] at h
  have x : Tendsto (fun y => (u y).2 + v y) l (𝓝 z.2) := by simpa using h.snd.add hv
  refine tendsto_nhdsWithin_iff.mpr ⟨h.fst.prodMk_nhds x, ?_⟩
  filter_upwards [he, hn, ((h.fst.sub_const 1).mul x).eventually (gt_mem_nhds hz.2.2)]
    with y hy hy' h' using ⟨hy.1, hy', h'⟩

/-- Joint continuity follows from forward samples alone, even at the corner. -/
theorem Expansions.continuous (E : Expansions f t) (i : ℕ) :
    ContinuousOn (fun z => t z i) window := by
  intro z hz
  apply continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt hz
  intro u hu
  obtain ⟨ε, hε, he⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨B, hB⟩ := estimate E hz i 0
  have M : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j ∈ range (i+2), move z (((j:ℝ)+0)*h) ∈ window := by
    rw [eventually_all_finset]
    intro j _
    have H := moved (l := 𝓝[>] (0:ℝ)) (u := fun _ => z) (v := fun h => ((j:ℝ)+0)*h)
      hz (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hz⟩)
      (by simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul (j:ℝ))
      (by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
          exact add_nonneg hz.2.1 (by positivity))
    exact H.eventually self_mem_nhdsWithin
  have L : Tendsto (fun h : ℝ => B * |h|^2) (𝓝[>] 0) (𝓝 0) := by
    have l : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (l.abs.pow 2).const_mul B
  obtain ⟨h, h0, hm, hb, hh⟩ := (eventually_mem_nhdsWithin.and
    (M.and ((L.eventually (gt_mem_nhds hε)).and
      ((eventually_swap_iff.mp hB).curry.filter_mono nhdsWithin_le_nhds)))).exists
  have hpos : 0 < h := h0
  have T (j : ℕ) (hj : j ∈ range (i+2)) :
      Tendsto (fun y => move y (((j:ℝ)+0)*h)) (𝓝[window] z) (𝓝[window] (move z (((j:ℝ)+0)*h))) := by
    have R : Continuous (fun y => move y (((j:ℝ)+0)*h)) := by unfold move; fun_prop
    have r := R.continuousWithinAt (s := window) (x := z)
    refine tendsto_nhdsWithin_iff.mpr ⟨r, ?_⟩
    have bound := (hm j hj).2.2
    filter_upwards [self_mem_nhdsWithin, ((r.fst.sub_const 1).mul r.snd).eventually
      (gt_mem_nhds bound)] with y hy hy'
    exact ⟨hy.1, add_nonneg hy.2.1 (by positivity), hy'⟩
  have W : ∀ᶠ y in 𝓝[window] z, ∀ j ∈ range (i+2), move y (((j:ℝ)+0)*h) ∈ window :=
    (eventually_all_finset _).mpr fun j hj => (T j hj).eventually self_mem_nhdsWithin
  refine ⟨_, (hh.and W), fun y => sample i f y 0 h, ?_, ?_⟩
  · exact (tendsto_finsetSum _ fun j hj =>
      ((E.cont _ (hm j hj)).tendsto.comp (T j hj)).const_mul (w i j)).div_const _
  · intro y hy
    apply he
    rw [Real.dist_eq, abs_sub_comm]
    simpa using (lt_of_le_of_lt (hy.1 hpos.ne' hy.2) hb)

private lemma along (hz : z ∈ window) :
    Tendsto (fun y => (z.1, y)) (𝓝[Ici 0] z.2) (𝓝[window] z) := by
  have Y : Tendsto id (𝓝[Ici 0] z.2) (𝓝 z.2) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds Y, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (Y.const_mul (z.1-1)).eventually (gt_mem_nhds hz.2.2)]
    with y hy hy' using ⟨hz.1, hy, hy'⟩

/-- Compare expansions at x and y on y+j(y-x). At zero the same proof
uses only inward increments. -/
theorem Expansions.derivative (E : Expansions f t) (hz : z ∈ window) (i : ℕ) :
    HasDerivWithinAt (fun x => t (z.1,x) i) ((i+1:ℝ) * t z (i+1)) (Ici 0) z.2 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  let l := 𝓝[Ici 0 \ {z.2}] z.2
  have Y : Tendsto id l (𝓝 z.2) := nhdsWithin_le_nhds
  have Z : Tendsto (fun y => (z.1,y)) l (𝓝[window] z) :=
    (along hz).mono_left (nhdsWithin_mono _ Set.sdiff_subset)
  have H : Tendsto (fun y => y-z.2) l (𝓝 0) := by simpa using Y.sub_const z.2
  have K : Tendsto (fun _ => z) l (𝓝[window] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hz⟩
  obtain ⟨B, hB⟩ := estimate E hz i 0
  obtain ⟨C, hC⟩ := estimate E hz i 1
  have M : ∀ᶠ y in l, ∀ j ∈ range (i+2), move z (((j:ℝ)+1)*(y-z.2)) ∈ window := by
    rw [eventually_all_finset]
    intro j _
    have A : Tendsto (fun y => ((j:ℝ)+1)*(y-z.2)) l (𝓝 0) :=
      by simpa using H.const_mul ((j:ℝ)+1)
    refine (moved hz K A ?_).eventually self_mem_nhdsWithin
    rcases hz.2.1.eq_or_lt with he | hp
    · filter_upwards [show ∀ᶠ y in l, y ∈ Set.Ici (0:ℝ) \ {z.2} from self_mem_nhdsWithin] with y hy
      have : 0 ≤ y := hy.1
      rw [← he]
      simp only [sub_zero]
      positivity
    · exact ((tendsto_const_nhds (x := z.2) |>.add A).eventually
        (eventually_ge_nhds (by simpa using hp : 0 < z.2+0)))
  have L : Tendsto (fun y => (B+C)*|y-z.2|) l (𝓝 0) := by simpa using H.abs.const_mul (B+C)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ L
  filter_upwards [(Z.prodMk H).eventually hB, (K.prodMk H).eventually hC, M,
    show ∀ᶠ y in l, y ∈ Set.Ici (0:ℝ) \ {z.2} from self_mem_nhdsWithin] with y b c hm hy
  have h : y-z.2 ≠ 0 := sub_ne_zero.mpr hy.2
  have e (j : ℕ) : move (z.1,y) (((j:ℝ)+0)*(y-z.2)) = move z (((j:ℝ)+1)*(y-z.2)) := by
    simp only [move, Prod.mk.injEq, true_and]
    ring
  have e' : sample i f (z.1,y) 0 (y-z.2) = sample i f z 1 (y-z.2) := by simp only [sample, e]
  have b' := b h (fun j hj => (e j).symm ▸ hm j hj)
  have c' := c h hm
  simp only [e', mul_zero, zero_mul, add_zero, mul_one] at b' c'
  rw [Real.norm_eq_abs, slope_def_field, div_sub' h, abs_div, div_le_iff₀ (abs_pos.mpr h)]
  apply abs_le.mpr
  obtain ⟨b₁,b₂⟩ := abs_le.mp b'
  obtain ⟨c₁,c₂⟩ := abs_le.mp c'
  constructor <;> linarith only [b₁,b₂,c₁,c₂]


/-- The coefficients really are the radial derivatives, divided by factorials. -/
theorem Expansions.iterated (E : Expansions f t) (i : ℕ) (hz : z ∈ window) :
    iteratedDerivWithin i (fun x => f (z.1,x)) (Ici 0) z.2 = i.factorial * t z i := by
  induction i generalizing z with
  | zero => simp [E.value z hz]
  | succ i ih =>
    have eq : iteratedDerivWithin i (fun x => f (z.1,x)) (Ici 0) =ᶠ[𝓝[Ici 0] z.2]
        fun y => (i.factorial : ℝ) * t (z.1,y) i := by
      filter_upwards [(along hz).eventually self_mem_nhdsWithin] with y hy using ih (z := (z.1,y)) hy
    rw [iteratedDerivWithin_succ, eq.derivWithin_eq (ih hz),
      ((E.derivative hz i).const_mul (i.factorial:ℝ)).derivWithin (uniqueDiffOn_Ici _ _ hz.2.1),
      Nat.factorial_succ]
    push_cast
    ring

/-- Joint continuity on the full window, with one-sided derivatives at x = 0. -/
theorem Expansions.joint (E : Expansions f t) (i : ℕ) :
    ContinuousOn (fun z => iteratedDerivWithin i (fun x => f (z.1,x)) (Ici 0) z.2) window :=
  (continuousOn_const.mul (E.continuous i)).congr fun _ hz => E.iterated i hz

end SparseLaw.RadialTaylor
