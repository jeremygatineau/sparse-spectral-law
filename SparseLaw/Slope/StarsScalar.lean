module

public import SparseLaw.Slope.Stars
public import SparseLaw.Slope.Triple
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Recovering the price from the diagonals of two stars

We bound the coefficients of the polynomial cancellation by compactness.
The second price may have zero inputs on the closed box. Only the first
price supplies the coercivity weights and the divisor. -/

noncomputable section
namespace SparseLaw.Slope.Stars
open Flow Set

private def poly (d p r s : ℝ) := d*p*r*(1-s)-s*(1-r)

private def errorCoeff (d p v U V L : ℝ) :=
  U * (d*p^2 - p*V^2/(p+v*V)) / ((p+U*V)*(p+U*L))

private lemma cancel {d p v U V L : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hv : 0 ≤ v) (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (e : L = v + V/(d*(p+v*V))) :
    poly d p (p/(p+U*V)) (p/(p+U*L)) = errorCoeff d p v U V L * v := by
  have aux : p*(d*p*L-V) = (d*p^2 - p*V^2/(p+v*V))*v := by
    rw [e]
    field_simp
    ring
  unfold poly errorCoeff
  calc
    _ = U * (p*(d*p*L-V)) / ((p+U*V)*(p+U*L)) := by field_simp; ring
    _ = _ := by rw [aux]; ring

private def err (d p v x y z : ℝ) :=
  errorCoeff d p v (v+(y+z)/d) (incoming d v x) (extended d p v x)

private lemma identity {d p v x y z : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    poly d p (shortRow d p v x y z).1 (longRow d p v x y z).1 =
      err d p v x y z * v := by
  apply cancel hd hp hv
  · positivity
  · unfold incoming; positivity
  · unfold extended incoming; positivity
  · rfl

private def weight (r : Tri) := (2/3:ℝ)*r.2*rest r

private lemma weight_pos {r : Tri} (hr : Inside r) : 0 < weight r := by
  exact mul_pos (mul_pos (by norm_num) hr.2.1) hr.2.2

private lemma row_inside {d p v b y z : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hv : 0 ≤ v) (hb : 0 < b) (hy : 0 < y) (hz : 0 < z) :
    Inside (row d p v b y z) := by
  unfold Inside rest row
  dsimp
  refine ⟨by positivity, by positivity, ?_⟩
  field_simp
  ring_nf
  positivity

private def scale (D a b c w j : ℝ) :=
  3*(a^2 + b^2/w + c^2/j)/D^2

private lemma square_bound {D a b c w j v i k f g δ : ℝ}
    (hD : 0 < D) (hw : 0 < w) (hj : 0 < j)
    (eq : D*δ = a*v + b*i + c*k) (hi : w*i^2 ≤ f) (hk : j*k^2 ≤ g) :
    δ^2 ≤ scale D a b c w j * (v^2 + (f+g)) := by
  have hf : 0 ≤ f := le_trans (by positivity) hi
  have hg : 0 ≤ g := le_trans (by positivity) hk
  let B := v^2 + (f+g)
  have h₁ : (a*v)^2 ≤ a^2 * B := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by unfold B; linarith) (sq_nonneg _)
  have term {r t m : ℝ} (hm : 0 < m) (ht : m*t^2 ≤ B) :
      (r*t)^2 ≤ r^2/m * B := by
    rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ hm]
    linear_combination r^2 * ht
  have h₂ := term (r := b) hw (hi.trans (show f ≤ B by unfold B; nlinarith))
  have h₃ := term (r := c) hj (hk.trans (show g ≤ B by unfold B; nlinarith))
  unfold scale
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← mul_pow, eq]
  change _ ≤ _ * B
  linear_combination 3*h₁ + 3*h₂ + 3*h₃ + sq_nonneg (a*v-b*i) +
    sq_nonneg (b*i-c*k) + sq_nonneg (c*k-a*v)

private def factor (d t a : ℝ) (r s R : Tri) :=
  scale (d*r.1*(1-s.1)) a (-(d*t*(1-s.1)+s.1)) (d*t*R.1+1-R.1)
    (weight r) (weight s)

private lemma compare {d q t e E v : ℝ} {r s R S : Tri} (hd : 0 < d)
    (hr : Inside r) (hs : Inside s) (hR : Inside R) (hS : Inside S)
    (hq : poly d q r.1 s.1 = e*v) (ht : poly d t R.1 S.1 = E*v) :
    (q-t)^2 ≤ factor d t (e-E) r s R * (v^2 + (triCost r R + triCost s S)) := by
  have hs' : 0 < 1-s.1 := by unfold Inside rest at hs; linarith [hs.2.1, hs.2.2]
  refine square_bound (mul_pos (mul_pos hd hr.1) hs') (weight_pos hr) (weight_pos hs)
    ?_ (triple_coercive hr hR) (triple_coercive hs hS)
  unfold poly at hq ht
  linear_combination hq - ht

section
variable {α : Type} [TopologicalSpace α] {a : α} {d : ℝ}
  {p v x y z : α → ℝ}

private lemma rows_cont (hd : 0 < d) (hp : 0 < p a) (hv : 0 ≤ v a)
    (hx : 0 ≤ x a) (hy : 0 ≤ y a) (hz : 0 ≤ z a)
    (cp : ContinuousAt p a) (cv : ContinuousAt v a)
    (cx : ContinuousAt x a) (cy : ContinuousAt y a) (cz : ContinuousAt z a) :
    ContinuousAt (fun i => shortRow d (p i) (v i) (x i) (y i) (z i)) a ∧
    ContinuousAt (fun i => longRow d (p i) (v i) (x i) (y i) (z i)) a ∧
    ContinuousAt (fun i => err d (p i) (v i) (x i) (y i) (z i)) a := by
  have cd : ContinuousAt (fun _ : α => d) a := continuousAt_const
  have ci : ContinuousAt (fun i => incoming d (v i) (x i)) a :=
    cv.add (cx.div cd hd.ne')
  have hi : 0 ≤ incoming d (v a) (x a) := by unfold incoming; positivity
  have hden : 0 < p a + v a * incoming d (v a) (x a) := by positivity
  have cpv := cp.add (cv.mul ci)
  have ce : ContinuousAt (fun i => extended d (p i) (v i) (x i)) a :=
    cv.add (ci.div (cd.mul cpv) (mul_pos hd hden).ne')
  have he : 0 ≤ extended d (p a) (v a) (x a) := by unfold extended; positivity
  have cu := cv.add ((cy.add cz).div cd hd.ne')
  have hu : 0 ≤ v a + (y a + z a)/d := by positivity
  have den {b : ℝ} (hb : 0 ≤ b) :
      0 < p a + (v a + (y a + z a)/d)*b := by positivity
  have row_cont {b : α → ℝ} (hb : 0 ≤ b a) (cb : ContinuousAt b a) :
      ContinuousAt (fun i => row d (p i) (v i) (b i) (y i) (z i)) a := by
    have c := cp.add (cu.mul cb)
    exact (cp.div c (den hb).ne').prodMk ((cb.mul cy).div (cd.mul c) (mul_pos hd (den hb)).ne')
  refine ⟨row_cont hi ci, row_cont he ce, ?_⟩
  exact (cu.mul ((cd.mul (cp.pow 2)).sub ((cp.mul (ci.pow 2)).div cpv hden.ne'))).div
    ((cp.add (cu.mul ci)).mul (cp.add (cu.mul ce))) (mul_pos (den hi) (den he)).ne'

private lemma factor_cont {t b : α → ℝ} {r s R : α → Tri} (hd : 0 < d)
    (hr : Inside (r a)) (hs : Inside (s a))
    (ct : ContinuousAt t a) (cb : ContinuousAt b a)
    (cr : ContinuousAt r a) (cs : ContinuousAt s a)
    (cR : ContinuousAt R a) :
    ContinuousAt (fun i => factor d (t i) (b i) (r i) (s i) (R i)) a := by
  have hs' : 0 < 1-(s a).1 := by unfold Inside rest at hs; linarith [hs.2.1, hs.2.2]
  have hr' := hr.1
  have wr := weight_pos hr
  have ws := weight_pos hs
  have cw {f : α → Tri} (cf : ContinuousAt f a) :
      ContinuousAt (fun i => weight (f i)) a := by unfold weight rest; fun_prop
  have cwr := cw cr
  have cws := cw cs
  unfold factor scale
  fun_prop (disch := positivity)
end

private abbrev Block := ℝ × ℝ × ℝ
private abbrev Params := Block × Block × Block

private def coeff (d : ℝ) (a : Params) :=
  let (q,t,v) := a.1
  let (x,y,z) := a.2.1
  let (X,Y,Z) := a.2.2
  factor d t (err d q v x y z - err d t v X Y Z)
    (shortRow d q v x y z) (longRow d q v x y z) (shortRow d t v X Y Z)

private def box (l u h R : ℝ) : Set Params :=
  (Icc l u ×ˢ Icc l u ×ˢ Icc 0 1) ×ˢ (Icc h R ×ˢ Icc h R ×ˢ Icc h R) ×ˢ
    (Icc 0 R ×ˢ Icc 0 R ×ˢ Icc 0 R)

private lemma coeff_cont {d l u h R : ℝ} (hd : 0 < d) (hl : 0 < l) (hh : 0 < h) :
    ContinuousOn (coeff d) (box l u h R) := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  have hq := hl.trans_le ha.1.1.1
  have ht := hl.trans_le ha.1.2.1.1
  have hv := ha.1.2.2.1
  have hx := hh.trans_le ha.2.1.1.1
  have hy := hh.trans_le ha.2.1.2.1.1
  have hz := hh.trans_le ha.2.1.2.2.1
  have c : ContinuousAt (fun i : Params => i) a := continuousAt_id
  obtain ⟨cr, cs, ce⟩ := rows_cont (a := a) hd hq hv hx.le hy.le hz.le
    c.fst.fst c.fst.snd.snd c.snd.fst.fst c.snd.fst.snd.fst c.snd.fst.snd.snd
  obtain ⟨cR, _, cE⟩ := rows_cont (a := a) hd ht hv ha.2.2.1.1 ha.2.2.2.1.1 ha.2.2.2.2.1
    c.fst.snd.fst c.fst.snd.snd c.snd.snd.fst c.snd.snd.snd.fst c.snd.snd.snd.snd
  refine factor_cont hd ?_ ?_ c.fst.snd.fst (ce.sub cE) cr cs cR
  · apply row_inside hd hq hv _ hy hz
    unfold incoming
    positivity
  · apply row_inside hd hq hv _ hy hz
    unfold extended incoming
    positivity

/-- Uniform recovery of the price difference from the two grouped comparisons. -/
theorem price_bound {d l u h R : ℝ} (hd : 1 < d) (hl : 0 < l) (hlu : l ≤ u)
    (hu : u < 1) (hh : 0 < h) (hr : h ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q t v x y z X Y Z : ℝ},
      q ∈ Icc l u → t ∈ Icc l u → v ∈ Ioc 0 1 →
      x ∈ Icc h R → y ∈ Icc h R → z ∈ Icc h R →
      X ∈ Icc 0 R → Y ∈ Icc 0 R → Z ∈ Icc 0 R →
      Inside (shortRow d q v x y z) → Inside (longRow d q v x y z) →
      Inside (shortRow d t v X Y Z) → Inside (longRow d t v X Y Z) →
      (q-t)^2 ≤ C*(v^2 + priceCost d q t v x y z X Y Z) := by
  have hd' := zero_lt_one.trans hd
  have compact : IsCompact (box l u h R) := by
    unfold box
    repeat' first | apply IsCompact.prod | exact isCompact_Icc
  have ne : (box l u h R).Nonempty := by
    have pl := left_mem_Icc.mpr hlu
    have ph := left_mem_Icc.mpr hr
    have pz := left_mem_Icc.mpr (hh.le.trans hr)
    exact ⟨((l,l,u),(h,h,h),(0,0,0)), ⟨pl,pl,hl.le.trans hlu,hu.le⟩, ⟨ph,ph,ph⟩, pz,pz,pz⟩
  obtain ⟨a, _, hB⟩ := compact.exists_isMaxOn ne (coeff_cont hd' hl hh)
  let B := coeff d a
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro q t v x y z X Y Z hq ht hv hx hy hz hX hY hZ ha hb hc he
  have hmem : ((q,t,v),(x,y,z),(X,Y,Z)) ∈ box l u h R :=
    ⟨⟨hq,ht,hv.1.le,hv.2⟩,⟨hx,hy,hz⟩,hX,hY,hZ⟩
  have bound := (hB hmem).trans (le_max_right 1 B)
  have eq₁ := identity hd' (hl.trans_le hq.1) hv.1.le (hh.le.trans hx.1)
    (hh.le.trans hy.1) (hh.le.trans hz.1)
  have eq₂ := identity hd' (hl.trans_le ht.1) hv.1.le hX.1 hY.1 hZ.1
  exact (compare hd' ha hb hc he eq₁ eq₂).trans (mul_le_mul_of_nonneg_right bound
    (add_nonneg (sq_nonneg _) (add_nonneg (tri_nn ha hc) (tri_nn hb he))))

end SparseLaw.Slope.Stars
