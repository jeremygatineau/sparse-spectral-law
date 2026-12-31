module

public import SparseLaw.Flow.RowTangent
public import SparseLaw.Flow.AtomCompare

@[expose] public section


/-! # Rows with monomers, and the functional that the regularized field maximizes

A field gives the diagonal and the edges at a root nonnegative weights and leaves
the missing mass of the row and of the column to two monomers. It may be random,
if it satisfies the transport identity. A measurable edge rule gives such a field. -/
open MeasureTheory Real Finset
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {d : ℝ≥0} {q η : ℝ} {W : Ω → Star} {s a b P : Ω → ℝ} {f g : Ω → ℕ → ℝ}

/-- A random flow seen at the root. Transport only needs to hold for the
weight times an integrable test of the two cut environments in tail-head order. -/
structure RandomFlow (d : ℝ≥0) (ρ : Measure Ω) (W : Ω → Star) (P : Ω → ℝ)
    (f g : Ω → ℕ → ℝ) : Prop where
  law : MeasurePreserving W ρ (roots d)
  mp : Measurable P
  mf : ∀ i, Measurable fun ω => f ω i
  mg : ∀ i, Measurable fun ω => g ω i
  cap : ∀ᵐ ω ∂ρ, P ω ≤ 1
  out : ∀ᵐ ω ∂ρ, (∀ i ∈ range (W ω).1.1, 0 ≤ f ω i) ∧
    ∑ i ∈ range (W ω).1.1, f ω i = P ω
  into : ∀ᵐ ω ∂ρ, (∀ i ∈ range (W ω).2.1, 0 ≤ g ω i) ∧
    ∑ i ∈ range (W ω).2.1, g ω i = P ω
  transport : ∀ h : Edge → ℝ, Measurable h → Integrable h (edges d) →
    (∫ ω, weighted (W ω) (f ω) h ∂ρ) =
      ∫ ω, weighted (W ω).swap (g ω) (h ∘ Prod.swap) ∂ρ

/-- A random field seen at the root, with monomers a in the row and b in the column.
The weights f and g belong to the outgoing and the incoming edges. -/
structure RandomField (d : ℝ≥0) (ρ : Measure Ω) (W : Ω → Star) (s a b : Ω → ℝ)
    (f g : Ω → ℕ → ℝ) : Prop where
  law : MeasurePreserving W ρ (roots d)
  ms : Measurable s
  ma : Measurable a
  mb : Measurable b
  mf : ∀ i, Measurable fun ω => f ω i
  mg : ∀ i, Measurable fun ω => g ω i
  nn : ∀ᵐ ω ∂ρ, 0 ≤ s ω ∧ 0 ≤ a ω ∧ 0 ≤ b ω
  out : ∀ᵐ ω ∂ρ, (∀ i ∈ range (W ω).1.1, 0 ≤ f ω i) ∧
    s ω + a ω + ∑ i ∈ range (W ω).1.1, f ω i = 1
  into : ∀ᵐ ω ∂ρ, (∀ i ∈ range (W ω).2.1, 0 ≤ g ω i) ∧
    s ω + b ω + ∑ i ∈ range (W ω).2.1, g ω i = 1
  transport : ∀ h : Edge → ℝ, Measurable h → Integrable h (edges d) →
    (∫ ω, weighted (W ω) (f ω) h ∂ρ) =
      ∫ ω, weighted (W ω).swap (g ω) (h ∘ Prod.swap) ∂ρ

/-- A field given by a measurable edge rule. -/
structure IsField (d : ℝ≥0) (s a b : Star → ℝ) (u : Edge → ℝ) : Prop where
  ms : Measurable s
  ma : Measurable a
  mb : Measurable b
  mu : Measurable u
  nn : ∀ᵐ w ∂roots d, 0 ≤ s w ∧ 0 ≤ a w ∧ 0 ≤ b w
  bu : ∀ᵐ e ∂edges d, u e ∈ Set.Icc (0:ℝ) 1
  out : ∀ᵐ w ∂roots d, s w + a w + incident u w = 1
  into : ∀ᵐ w ∂roots d, s w + b w + incident (u ∘ Prod.swap) w.swap = 1

/-- Entropy and prices of one row with diagonal s, monomer a and n edges. -/
def rowValue (d : ℝ≥0) (q η : ℝ) (n : ℕ) (s a : ℝ) (f : ℕ → ℝ) :=
  rowEntropy n s a f + s*log q - (∑ i ∈ range n, f i)*log d + 2*a*log η

/-- The mean value of a field, averaged over the row and the column. -/
def potential (d : ℝ≥0) (q η : ℝ) (ρ : Measure Ω) (W : Ω → Star) (s a b : Ω → ℝ)
    (f g : Ω → ℕ → ℝ) :=
  (∫ ω, rowValue d q η (W ω).1.1 (s ω) (a ω) (f ω) +
    rowValue d q η (W ω).2.1 (s ω) (b ω) (g ω) ∂ρ)/2

/-- The value of a field given by an edge rule. -/
abbrev fieldValue (d : ℝ≥0) (q η : ℝ) (s a b : Star → ℝ) (u : Edge → ℝ) :=
  potential d q η (roots d) id s a b (fun w i => u (cut w i)) (fun w i => u (cut w.swap i).swap)

/-- Edge rules satisfy the transport identity by Poisson insertion. -/
theorem IsField.random {s a b : Star → ℝ} {u : Edge → ℝ} (F : IsField d s a b u) :
    RandomField d (roots d) id s a b (fun w i => u (cut w i)) (fun w i => u (cut w.swap i).swap) := by
  refine ⟨.id _, F.ms, F.ma, F.mb, fun i => F.mu.comp (measurable_cut i),
    fun i => F.mu.comp (measurable_swap.comp ((measurable_cut i).comp measurable_swap)),
    F.nn, ?_, ?_, fun h mh ih => ?_⟩
  · filter_upwards [F.out, ae_cut F.bu] with w e k using ⟨fun i hi => (k i hi).1, e⟩
  · filter_upwards [F.into, (swap_roots d).quasiMeasurePreserving.ae
      (ae_cut ((swap_edges d).quasiMeasurePreserving.ae F.bu))] with w e k
      using ⟨fun i hi => (k i hi).1, e⟩
  · let k := fun e => u e * h e
    have mk : Measurable k := F.mu.mul mh
    have ik : Integrable k (edges d) := ih.bdd_mul (c := 1) F.mu.aestronglyMeasurable
      (F.bu.mono fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2)
    have E := (integral_incident mk ik).2
    have E' := (integral_incident (mk.comp measurable_swap)
      ((swap_edges d).integrable_comp_of_integrable ik)).2
    have sw := swap_integral (μ := sides d) (incident (k ∘ Prod.swap))
    have sk := swap_integral (μ := poisson d) k
    change (∫ w, incident k w ∂roots d) = ∫ w, incident (k ∘ Prod.swap) w.swap ∂roots d
    unfold roots edges at *
    rw [sw, E, E', ← sk]
    rfl

private lemma measurable_rowValue {N : Ω → ℕ} (mN : Measurable N) (ms : Measurable s)
    (ma : Measurable a) (mf : ∀ i, Measurable fun ω => f ω i) :
    Measurable fun ω => rowValue d q η (N ω) (s ω) (a ω) (f ω) := by
  have sum {k : ℝ → ℝ} (mk : Measurable k) : Measurable fun ω => ∑ i ∈ range (N ω), k (f ω i) := by
    have m : Measurable (fun p : ℕ × Ω => ∑ i ∈ range p.1, k (f p.2 i)) :=
      measurable_from_prod_countable_right fun n =>
        Finset.measurable_fun_sum (f := fun i ω => k (f ω i)) (range n) fun i _ => mk.comp (mf i)
    exact m.comp (mN.prodMk measurable_id)
  have mb : Measurable bit := by unfold bit; fun_prop
  have := sum mb
  have := sum measurable_id
  simp only [id_eq] at this
  unfold rowValue rowEntropy
  fun_prop

private lemma rowValue_abs {n : ℕ} {s a : ℝ} {f : ℕ → ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hf : ∀ i ∈ range n, 0 ≤ f i) (e : s + a + ∑ i ∈ range n, f i = 1) :
    |rowValue d q η n s a f| ≤ n + (3 + |log q| + |log d| + 2*|log η|) := by
  have S := sum_nonneg hf
  have l := rowEntropy_nonneg hs ha hf e
  have u := rowEntropy_le hs ha hf e
  have k {t c : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) : |t*c| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg h]; exact mul_le_of_le_one_left (abs_nonneg c) h'
  have A := abs_le.1 (k (c := log q) hs (by linarith))
  have B := abs_le.1 (k (c := log d) S (by linarith))
  have C := abs_le.1 (k (c := log η) ha (by linarith))
  unfold rowValue
  rw [abs_le]; constructor <;> linarith [A.1, A.2, B.1, B.2, C.1, C.2]

/-- The potential is a genuine expectation: both rows have integrable value. -/
lemma RandomField.integrable (F : RandomField d ρ W s a b f g) (q η : ℝ) :
    Integrable (fun ω => rowValue d q η (W ω).1.1 (s ω) (a ω) (f ω)) ρ ∧
    Integrable (fun ω => rowValue d q η (W ω).2.1 (s ω) (b ω) (g ω)) ρ := by
  have i := (degree_mean d).1
  have c := integrable_const (μ := ρ) (3 + |log q| + |log (d:ℝ)| + 2*|log η|)
  have mW := F.law.measurable
  constructor
  · refine ((F.law.integrable_comp_of_integrable i).add c).mono'
      (measurable_rowValue mW.fst.fst F.ms F.ma F.mf).aestronglyMeasurable ?_
    filter_upwards [F.nn, F.out] with ω h k using rowValue_abs h.1 h.2.1 k.1 k.2
  · refine ((((swap_roots d).comp F.law).integrable_comp_of_integrable i).add c).mono'
      (measurable_rowValue mW.snd.fst F.ms F.mb F.mg).aestronglyMeasurable ?_
    filter_upwards [F.nn, F.into] with ω h k using rowValue_abs h.1 h.2.2 k.1 k.2

end SparseLaw.Flow
