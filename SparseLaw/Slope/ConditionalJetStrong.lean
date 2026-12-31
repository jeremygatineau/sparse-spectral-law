module

public import SparseLaw.Slope.ConditionalJetAmplitude
public import SparseLaw.Tools.RectSmooth

@[expose] public section


/-! # From the surviving-tree differences to strong derivatives

The second coordinate of RectSlopes is a singleton, so its first
difference already has empty domain. The horizontal calculus applies
unchanged at both endpoints.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet
variable {I : Type} {P : I → Parameters} {l : Filter (Node I)} {k : ℕ}
  {Y : Node I → Ω → ℝ} {δ : Node I → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def inLp (P : Parameters) (p : ℝ≥0∞) (Y : Ω → ℝ) : Lp ℝ p P.env := by
  classical exact if h : MemLp Y p P.env then h.toLp Y else 0

omit [Fact (1 ≤ p)] in
private lemma inLp_diff {Q : Parameters} {f g : Ω → ℝ} (hf : MemLp f p Q.env)
    (hg : MemLp g p Q.env) (a : ℝ) :
    inLp Q p (fun w => a * (f w - g w)) = a • (inLp Q p f - inLp Q p g) := by
  change inLp Q p (a • (f-g)) = _
  rw [inLp,dite_eq_left ((hf.sub hg).const_smul a),MemLp.toLp_const_smul a (hf.sub hg),
    MemLp.toLp_sub hf hg,inLp,dite_eq_left hf,inLp,dite_eq_left hg]

omit [Fact (1 ≤ p)] in
lemma values (hp : p ≠ ∞) (H : Tame (base P) l Y)
    (D : Tame (base P) l (fun z _ => δ z)) :
    ∀ᶠ C in atTop, ∀ᶠ z in l, MemLp (Y z) p (base P z).env ∧
      ‖(δ z, inLp (base P z) p (Y z))‖ ≤ C := by
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hp
  have e := hn.le.trans (by exact_mod_cast (Nat.le_succ n) : (n:ENNReal) ≤ ((n+1:ℕ):ENNReal))
  obtain ⟨A,_,a⟩ := H.control (n+1) (by omega)
  obtain ⟨B,_,b⟩ := D.scalar
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B] with C u v
  filter_upwards [a,b] with z h y
  have m := h.1.mono_exponent e
  refine ⟨m,?_⟩
  rw [Prod.norm_def,inLp,dite_eq_left m,Lp.norm_toLp]
  exact max_le (y.trans v) ((ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le e)).trans (h.2.trans u))

lemma nodes {s : Set (Node (Node I))} (hs : s ∈ pairs l) :
    ∃ t ∈ l, ∀ z, anchor z ∈ t → active z ∈ t → z.2 ≠ z.1.2 → z ∈ s := by
  obtain ⟨u,hu,v,hv,e⟩ := mem_inf_principal.mp hs |> mem_inf_iff_superset.mp
  obtain ⟨t,ht,a⟩ := hu
  obtain ⟨r,hr,b⟩ := hv
  exact ⟨t ∩ r,inter_mem ht hr,fun z h g ne => e ⟨a h.1,b g.2⟩ ne⟩

private lemma empty_rect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) (k : ℕ) (A : Set ℝ) (f : ℝ → ℝ → E) : RectSlopes C k A ∅ f := by
  induction k generalizing A f with
  | zero => exact fun _ _ _ h => h.elim
  | succ k ih => exact ⟨fun _ _ _ h => h.elim,fun _ _ => ih _ _,fun _ h => h.elim⟩

theorem rectangles (hp : p ≠ ∞) (H : Regular k P l Y)
    (D : Regular k P l (fun z _ => δ z)) :
    ∀ᶠ C in atTop, ∃ s ∈ l, ∀ i A, (∀ x ∈ A, (i,x) ∈ s) →
      RectSlopes C k A {0} (fun x _ => (δ (i,x),inLp (P i) p (Y (i,x)))) := by
  induction k generalizing I with
  | zero =>
    exact (values hp H D).mono fun _ h => ⟨_,h,fun i A m x hx _ _ => (m x hx).2⟩
  | succ k ih =>
    have h := ih (δ := quot δ) H.2.2.2 D.2.2.2
    filter_upwards [values hp H.tame D.tame,h] with C v ⟨s,hs,S⟩
    obtain ⟨u,hu,U⟩ := nodes hs
    refine ⟨_,inter_mem v hu,fun i A m =>
      ⟨fun x hx _ _ => (m x hx).1.2,fun x hx => ?_,fun y hy => ?_⟩⟩
    · refine (S (i,x) (A \ {x}) (fun z hz => U _ (m x hx).2 (m z hz.1).2 hz.2)).cong ?_
      intro z hz _ _
      rw [slope_def_module]
      apply Prod.ext
      · rfl
      · exact (inLp_diff (Q := P i) (m z hz.1).1.1 (m x hx).1.1 (z-x)⁻¹).symm
    · rw [show y = 0 from hy,sdiff_self]
      exact empty_rect _ _ _ _

lemma uniform_interval {D : ℝ≥0} {s : Set (Node (Degree D))} (h : s ∈ near D) :
    ∃ u > (0:ℝ), ∀ i : Degree D, ∀ x ∈ Icc 0 u, (i,x) ∈ s := by
  obtain ⟨a,p,b,q,r⟩ := mem_prod_iff.mp h
  obtain ⟨u,v,w⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp q
  exact ⟨u,v,fun i x hx => r ⟨(show ∀ i, i ∈ a from fun i => (mem_top.mp p).symm ▸ mem_univ i) i,w hx⟩⟩

end SparseLaw.Slightly.ConditionalJet
