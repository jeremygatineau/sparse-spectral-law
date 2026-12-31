module

public import SparseLaw.Edge.Family
public import SparseLaw.Tools.BoundedSlopes

@[expose] public section


/-! Smoothness of the solution family at the edge.

A family u(i, y) of functions of the environment is k times smooth in the real parameter y if its
iterated difference quotients at distinct points are bounded in every L^p up to order k (`Smooth`).
Sums, products, child sums and means preserve this property, by the Leibniz rule for quotients.

The quotient of two solutions of a linear system solves the same system, with the quotients of the
data in the forcing term. So `Admissible.solve` bounds all quotients by induction (`linear_smooth`).
For the edge equation the exact difference system `Sol.difference` is linear, and its coefficients
are polynomials in the two solutions. This gives the main theorem `Sol.smooth`: the solution curve
h ↦ (δ h, Y h) at q = 1 - h is smooth up to h = 0. No derivative has to be constructed in L^p. For
scalar curves the bounds give classical derivatives (`Smooth.contDiffWithinAt`). -/
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open scoped NNReal ContDiff
noncomputable section
namespace SparseLaw.AmplitudeEdge
open Stationary Stationary.Tree

variable {d : ℝ≥0} {I J : Type} {l : Filter (I × ℝ)} {k : ℕ} {u v : I × ℝ → Env → ℝ}

/-! ### Difference quotients -/

/-- Two distinct points x ≠ y on one fibre, in the form ((i, x), y). -/
def two (l : Filter (I × ℝ)) : Filter ((I × ℝ) × ℝ) :=
  comap Prod.fst l ⊓ comap (fun z => (z.1.1, z.2)) l ⊓ 𝓟 {z | z.2 ≠ z.1.2}

/-- The difference quotient (u(i,y) - u(i,x))/(y - x), as a function of y with parameter (i, x). -/
def quot (u : I × ℝ → Env → ℝ) (z : (I × ℝ) × ℝ) (w : Env) : ℝ :=
  (z.2 - z.1.2)⁻¹ * (u (z.1.1, z.2) w - u z.1 w)

lemma two_fst : Tendsto Prod.fst (two l) l := tendsto_comap.mono_left (inf_le_left.trans inf_le_left)

lemma two_snd : Tendsto (fun z : (I × ℝ) × ℝ => (z.1.1, z.2)) (two l) l :=
  tendsto_comap.mono_left (inf_le_left.trans inf_le_right)

lemma two_ne : ∀ᶠ z in two l, z.2 - z.1.2 ≠ 0 :=
  mem_inf_of_right (mem_principal.mpr fun _ => sub_ne_zero.mpr)

lemma side_quot (b : Bool) (z : (I × ℝ) × ℝ) :
    side d b (quot u z) = quot (fun x => side d b (u x)) z := by
  funext w; unfold quot; rw [side_mul, side_sub]

/-- All iterated difference quotients of order at most k are bounded in every L^p. -/
def Smooth (d : ℝ≥0) : ℕ → ∀ {I : Type}, Filter (I × ℝ) → (I × ℝ → Env → ℝ) → Prop
  | 0, _, l, u => Tame d l u (fun _ => 1)
  | k+1, _, l, u => Tame d l u (fun _ => 1) ∧ Smooth d k (two l) (quot u)

namespace Smooth

lemma tame (h : Smooth d k l u) : Tame d l u (fun _ => 1) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma pred (h : Smooth d (k+1) l u) : Smooth d k l u := by
  induction k generalizing I with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1, ih h.2⟩

lemma congr (h : Smooth d k l u) (mv : ∀ x, Measurable (v x))
    (e : ∀ᶠ x in l, u x =ᵐ[poisson d] v x) : Smooth d k l v := by
  induction k generalizing I with
  | zero => exact Tame.congr h mv e
  | succ k ih =>
    refine ⟨h.1.congr mv e, ih h.2 (fun z => ((mv _).sub (mv _)).const_mul _) ?_⟩
    filter_upwards [two_fst.eventually e, two_snd.eventually e] with z e₁ e₂
    filter_upwards [e₁, e₂] with w e₁ e₂
    simp only [quot, e₁, e₂]

/-- Reparametrization of the fibres. -/
lemma pull {l' : Filter (J × ℝ)} (h : Smooth d k l u) {φ : J → I}
    (t : Tendsto (fun x => (φ x.1, x.2)) l' l) : Smooth d k l' (fun x => u (φ x.1, x.2)) := by
  induction k generalizing I J with
  | zero => exact Tame.comp h t
  | succ k ih =>
    refine ⟨h.1.comp t, ih h.2 (φ := fun x : J × ℝ => (φ x.1, x.2)) ?_⟩
    refine tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (t.comp two_fst),
      tendsto_comap_iff.mpr (t.comp two_snd)⟩, ?_⟩
    exact tendsto_principal.mpr (two_ne.mono fun _ => sub_ne_zero.mp)

/-- A function of the parameter alone. -/
lemma fixed {v : I → Env → ℝ} (h : Tame d l (fun x => v x.1) (fun _ => 1)) :
    Smooth d k l (fun x => v x.1) := by
  induction k generalizing I with
  | zero => exact h
  | succ k ih =>
    have e : quot (fun x : I × ℝ => v x.1) = fun _ _ => 0 := by funext z w; simp [quot]
    exact ⟨h, e ▸ ih (v := fun _ _ => 0) (Tame.const (isBigO_zero _ _))⟩

lemma const (c : ℝ) : Smooth d k l (fun _ _ => c) :=
  fixed (v := fun _ _ => c) (Tame.const (isBigO_const_const c one_ne_zero _))

lemma add (h : Smooth d k l u) (g : Smooth d k l v) : Smooth d k l (fun x w => u x w + v x w) := by
  induction k generalizing I with
  | zero => exact Tame.add h g
  | succ k ih =>
    refine ⟨h.1.add g.1, ?_⟩
    convert ih h.2 g.2 using 3
    simp only [quot]; ring

/-- The Leibniz rule: the quotient of u v is (quotient of u) v(y) + u(x) (quotient of v). -/
lemma mul (h : Smooth d k l u) (g : Smooth d k l v) : Smooth d k l (fun x w => u x w * v x w) := by
  induction k generalizing I with
  | zero => exact Tame.mul_one h g
  | succ k ih =>
    refine ⟨h.1.mul_one g.1, ?_⟩
    convert (ih h.2 (g.pred.pull two_snd)).add (ih (fixed (h.1.comp two_fst)) g.2) using 3
    simp only [quot]; ring

lemma neg (h : Smooth d k l u) : Smooth d k l (fun x w => - u x w) := by
  simpa using (const (-1)).mul h

lemma sub (h : Smooth d k l u) (g : Smooth d k l v) : Smooth d k l (fun x w => u x w - v x w) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma pow (h : Smooth d k l u) (n : ℕ) : Smooth d k l (fun x w => u x w ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma side (h : Smooth d k l u) (hd : 0 < (d:ℝ)) (b : Bool) :
    Smooth d k l (fun x => AmplitudeEdge.side d b (u x)) := by
  induction k generalizing I with
  | zero => exact Tame.side h hd b
  | succ k ih =>
    refine ⟨h.1.side hd b, ?_⟩
    simpa only [side_quot] using ih h.2

/-- The mean. -/
lemma integral (h : Smooth d k l u) : Smooth d k l (fun x _ => ∫ w, u x w ∂poisson d) := by
  induction k generalizing I with
  | zero => exact Tame.const (Tame.integral h)
  | succ k ih =>
    refine ⟨.const h.1.integral, (ih h.2).congr (fun _ => measurable_const) ?_⟩
    filter_upwards [two_fst.eventually h.1.integrable, two_snd.eventually h.1.integrable] with z a b
    exact .of_forall fun w => by simp only [quot, integral_const_mul, integral_sub b a]

/-- The function 1/(1 - y) of the point. -/
lemma inv (t : Tendsto Prod.snd l (𝓝 0)) : Smooth d k l (fun x _ => 1 / (1 - x.2)) := by
  have lim {I : Type} {l : Filter (I × ℝ)} (t : Tendsto Prod.snd l (𝓝 0)) :
      Tendsto (fun x : I × ℝ => 1 - x.2) l (𝓝 1) := by simpa using t.const_sub 1
  have T {I : Type} {l : Filter (I × ℝ)} (t : Tendsto Prod.snd l (𝓝 0)) :
      Tame d l (fun x _ => 1 / (1 - x.2)) (fun _ => 1) :=
    .const (by simpa only [one_div] using ((lim t).inv₀ one_ne_zero).isBigO_one ℝ)
  induction k generalizing I with
  | zero => exact T t
  | succ k ih =>
    have ne := (lim t).eventually_ne one_ne_zero
    refine ⟨T t, ((fixed (v := fun x _ => 1 / (1 - x.2)) ((T t).comp two_fst)).mul
      (ih (t.comp two_snd : Tendsto Prod.snd (two l) (𝓝 0)))).congr (fun _ => measurable_const) ?_⟩
    filter_upwards [two_fst.eventually ne, two_snd.eventually ne, two_ne] with z a b c
    refine .of_forall fun w => ?_
    simp only [quot]
    field_simp
    ring

/-- Uniform bounds in every L^p are uniform bounds for functions that do not depend on the
environment. -/
lemma slopes {c : I × ℝ → ℝ} (h : Smooth d k l (fun x _ => c x)) : ∀ᶠ C in atTop, ∃ s ∈ l,
    ∀ i A, (∀ x ∈ A, (i, x) ∈ s) → BddSlopes C k A (fun y => c (i, y)) := by
  have B {I : Type} {l : Filter (I × ℝ)} {c : I × ℝ → ℝ} (h : Tame d l (fun x _ => c x) (fun _ => 1)) :
      ∀ᶠ C in atTop, ∀ᶠ x in l, |c x| ≤ C := by
    obtain ⟨C, hC⟩ := h.ofFun.bound
    filter_upwards [eventually_ge_atTop C] with C' hC'
    exact hC.mono fun x b => b.trans (by simpa using hC')
  induction k generalizing I with
  | zero => exact (B h).mono fun C b => ⟨_, b, fun i A hA y m => hA y m⟩
  | succ k ih =>
    filter_upwards [B h.1, ih (c := fun z => (z.2 - z.1.2)⁻¹ * (c (z.1.1, z.2) - c z.1)) h.2]
      with C b ⟨s, hs, H⟩
    obtain ⟨t, ht, r, hr, e⟩ : ∃ t ∈ l, ∃ r ∈ l, ∀ i x y, (i, x) ∈ t → (i, y) ∈ r → y ≠ x →
        ((i, x), y) ∈ s := by
      obtain ⟨u, hu, v, hv, e⟩ := mem_inf_principal.mp hs |> mem_inf_iff_superset.mp
      obtain ⟨t, ht, a⟩ := hu
      obtain ⟨r, hr, b⟩ := hv
      exact ⟨t, ht, r, hr, fun i x y hx hy ne => e ⟨a hx, b hy⟩ ne⟩
    refine ⟨_, inter_mem b (inter_mem ht hr), fun i A hA => ⟨fun y m => (hA y m).1, fun x m => ?_⟩⟩
    refine (H (i, x) (A \ {x}) fun y n => e i x y (hA x m).2.1 (hA y n.1).2.2 n.2).congr fun y _ => ?_
    simp only [slope_def_field, div_eq_inv_mul]

/-- A scalar curve on h ≥ 0 with bounded quotients of every order is smooth up to h = 0. -/
theorem contDiffWithinAt {c : ℝ → ℝ}
    (h : ∀ k, Smooth d k (comap (Prod.snd : Unit × ℝ → ℝ) (𝓝[≥] 0)) (fun x _ => c x.2)) :
    ContDiffWithinAt ℝ ∞ c (Ici 0) 0 := by
  refine contDiffWithinAt_infty.mpr fun k => ?_
  obtain ⟨C, s, ⟨t, ht, sub⟩, H⟩ := (h (k+1)).slopes.exists
  obtain ⟨ρ, r0, hρ⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp ht
  exact ((H () (Ico 0 ρ) fun x m => sub (hρ m)).contDiffOn (uniqueDiffOn_Ico 0 ρ) 0
    ⟨le_rfl, r0⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE r0)

end Smooth

/-! ### Linear systems -/

/-- The quotients of a family with constant mean are centred, so they solve a linear system as soon as
they satisfy its equation. -/
private lemma quot_solves {U : I × ℝ → Env → ℝ} {m : ℝ} (T : Tame d l U (fun _ => 1))
    (c : ∀ᶠ x in l, (∫ w, U x w ∂poisson d) = m) {a b g f : (I × ℝ) × ℝ → Env → ℝ}
    {ρ : (I × ℝ) × ℝ → ℝ} (e : ∀ᶠ z in two l, ∀ᵐ w ∂poisson d, quot U z w =
      a z w * side d true (quot U z) w + b z w * side d false (quot U z) w + ρ z * g z w + f z w) :
    Solves d (two l) a b g f (quot U) ρ := by
  refine ⟨fun z => ((T.meas _).sub (T.meas _)).const_mul _, fun p => ?_, ?_, e⟩
  · filter_upwards [two_fst.eventually (T.mem p), two_snd.eventually (T.mem p)] with z h₁ h₂
      using (h₂.sub h₁).const_mul _
  · filter_upwards [two_fst.eventually c, two_snd.eventually c, two_fst.eventually T.integrable,
      two_snd.eventually T.integrable] with z h₁ h₂ i₁ i₂
    simp only [quot, integral_const_mul, integral_sub i₂ i₁, h₁, h₂, sub_self, mul_zero]

/-- Solutions of a linear system with smooth data are smooth. -/
theorem linear_smooth (hd : 1 < (d:ℝ)) {a b g f U : I × ℝ → Env → ℝ} {r : I × ℝ → ℝ}
    (H : Admissible d l a b g) (ha : Smooth d k l a) (hb : Smooth d k l b) (hg : Smooth d k l g)
    (hf : Smooth d k l f) (S : Solves d l a b g f U r) :
    Smooth d k l U ∧ Smooth d k l (fun x _ => r x) := by
  have dp : 0 < (d:ℝ) := by linarith
  induction k generalizing I with
  | zero => exact (H.solve hd S hf).imp_right Tame.const
  | succ k ih =>
    obtain ⟨sU, sr⟩ := ih H ha.pred hb.pred hg.pred hf.pred S
    have sF := (((ha.2.mul ((sU.side dp true).pull two_snd)).add
      (hb.2.mul ((sU.side dp false).pull two_snd))).add ((sr.pull two_snd).mul hg.2)).add hf.2
    obtain ⟨sQ, sρ⟩ := ih (H.comp two_fst) (.fixed (ha.1.comp two_fst)) (.fixed (hb.1.comp two_fst))
      (.fixed (hg.1.comp two_fst)) sF
      (quot_solves (ρ := fun z => (z.2 - z.1.2)⁻¹ * (r (z.1.1, z.2) - r z.1)) sU.tame S.centered (by
        filter_upwards [two_fst.eventually S.eq, two_snd.eventually S.eq] with z h₁ h₂
        filter_upwards [h₁, h₂] with w e₁ e₂
        rw [side_quot, side_quot]
        simp only [quot]
        rw [e₂, e₁]; ring))
    exact ⟨⟨sU.tame, sQ⟩, sr.tame, sρ⟩

/-! ### The solution family -/

/-- The normalized solutions at q = 1 - h, with a shift that does not depend on h, are smooth in h. -/
theorem Sol.smooth (hd : 1 < (d:ℝ)) {δ : I × ℝ → ℝ} {τ : I → ℝ} {Y : I × ℝ → Env → ℝ}
    (S : Sol d l (fun x => 1 - x.2) δ (fun x => τ x.1) Y) (k : ℕ) :
    Smooth d k l Y ∧ Smooth d k l (fun x _ => δ x) := by
  have dp : 0 < (d:ℝ) := by linarith
  have t : Tendsto Prod.snd l (𝓝 0) := by simpa using S.tq.const_sub 1
  induction k with
  | zero => exact ⟨S.tame, Tame.const (S.tδ.isBigO_one ℝ)⟩
  | succ k ih =>
    obtain ⟨sY, sδ⟩ := ih
    have S₁ := S.comp two_fst
    have S₂ := S.comp two_snd
    have sN : Smooth d k l (arm d false (fun x => τ x.1) Y) :=
      (Smooth.fixed (v := fun i _ => τ i) (.const (S.tτ.isBigO_one ℝ))).add (sY.side dp false)
    have sE : Smooth d k l (damp d δ (fun x => τ x.1) Y) := (Smooth.const 1).sub (sδ.mul (sN.mul sY))
    have Y₂ := sY.pull two_snd
    have E₂ := sE.pull two_snd
    have q₂ := (Smooth.inv (d := d) (k := k) t).pull two_snd
    have Y₁ : Smooth d k (two l) (fun z => Y z.1) := .fixed (sY.tame.comp two_fst)
    have E₁ : Smooth d k (two l) (fun z => damp d δ (fun x => τ x.1) Y z.1) := .fixed (sE.tame.comp two_fst)
    have N₁ : Smooth d k (two l) (fun z => arm d false (fun x => τ x.1) Y z.1) := .fixed (sN.tame.comp two_fst)
    obtain ⟨sQ, sρ⟩ := linear_smooth hd (S₁.admissible S₂ hd (S₁.coefD_tame S₂ hd) (S₁.meanD S₂ hd))
      (q₂.mul (E₁.mul E₂)) (((sδ.pull two_snd).mul (Y₁.mul Y₂)).neg) ((N₁.mul (Y₁.mul Y₂)).neg)
      (q₂.mul (Y₁.mul E₂))
      (quot_solves (ρ := fun z => (z.2 - z.1.2)⁻¹ * (δ (z.1.1, z.2) - δ z.1)) S.tame S.unit (by
        filter_upwards [S₁.difference S₂, two_ne] with z h ne
        filter_upwards [h] with w e
        rw [side_quot, side_quot]
        simp only [side_sub] at e
        simp only [quot]
        rw [e]
        simp only [coefQ, damp, arm]
        field_simp
        ring))
    exact ⟨⟨sY.tame, sQ⟩, sδ.tame, sρ⟩

end SparseLaw.AmplitudeEdge
