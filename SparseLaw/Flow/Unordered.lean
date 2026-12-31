module

public import SparseLaw.Flow.FieldBudget

@[expose] public section


/-! # Rules that ignore the order of the lists

Two environments are isomorphic if the lists of children can be matched at every
vertex, on each side separately. An edge rule is unordered if it takes the same
value on isomorphic pairs. The regularized weight agrees almost surely with such a
rule, because the iterates that start from a constant do not see the orders. -/
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary Stationary.Tree

/-- Isomorphism of rooted directed trees. Some relation R contains the pair (u,v),
and for each pair in R the children on each side have a bijection inside R. -/
def Iso (u v : Env) : Prop := ∃ R : Env → Env → Prop, R u v ∧ ∀ u v, R u v → ∀ b,
  ∃ σ : Fin (offspring.size u b) ≃ Fin (offspring.size v b),
    ∀ i, R (offspring.child u b i) (offspring.child v b (σ i))

/-- An edge rule that does not depend on the orders of any of the lists of children. -/
def Unordered (f : Edge → ℝ) : Prop :=
  ∀ e e' : Edge, Iso e.1 e'.1 → Iso e.2 e'.2 → f e = f e'

/-- Isomorphism is inherited by matched children. -/
lemma Iso.children {u v : Env} (h : Iso u v) (b : Bool) :
    ∃ σ : Fin (offspring.size u b) ≃ Fin (offspring.size v b),
      ∀ i, Iso (offspring.child u b i) (offspring.child v b (σ i)) := by
  obtain ⟨R,r,H⟩ := h
  obtain ⟨σ,k⟩ := H u v r b
  exact ⟨σ, fun i => ⟨R, k i, H⟩⟩

/-- Matching the children of the root suffices. -/
lemma Iso.of_children {u v : Env} (h : ∀ b, ∃ σ : Fin (offspring.size u b) ≃ Fin (offspring.size v b),
    ∀ i, Iso (offspring.child u b i) (offspring.child v b (σ i))) : Iso u v := by
  refine ⟨fun x y => Iso x y ∨ (x = u ∧ y = v), .inr ⟨rfl,rfl⟩, ?_⟩
  rintro x y (k | ⟨rfl,rfl⟩) b
  · obtain ⟨σ,k⟩ := k.children b; exact ⟨σ, fun i => .inl (k i)⟩
  · obtain ⟨σ,k⟩ := h b; exact ⟨σ, fun i => .inl (k i)⟩

lemma Iso.refl (u : Env) : Iso u u :=
  ⟨Eq, rfl, by rintro u _ rfl b; exact ⟨.refl _, fun _ => rfl⟩⟩

lemma Iso.symm {u v : Env} : Iso u v → Iso v u := fun ⟨R,r,H⟩ => ⟨fun x y => R y x, r, fun x y h b => by
  obtain ⟨σ,k⟩ := H y x h b
  exact ⟨σ.symm, fun i => by simpa only [σ.apply_symm_apply] using k (σ.symm i)⟩⟩

lemma Iso.trans {u v w : Env} : Iso u v → Iso v w → Iso u w := fun ⟨R,r,H⟩ ⟨S,s,K⟩ =>
  ⟨fun x z => ∃ y, R x y ∧ S y z, ⟨v,r,s⟩, fun x z ⟨y,h,h'⟩ b => by
    obtain ⟨σ,k⟩ := H x y h b
    obtain ⟨τ,l⟩ := K y z h' b
    exact ⟨σ.trans τ, fun i => ⟨_, k i, l (σ i)⟩⟩⟩

/-- Permuting both lists at the root and replacing each child by an isomorphic one gives an
isomorphic environment. Entries of a list beyond its length play no role. -/
lemma iso_pack {s s' t t' : Side} (hs : ∃ σ : Fin s.1 ≃ Fin s'.1, ∀ i : Fin s.1, Iso (s.2 i) (s'.2 (σ i)))
    (ht : ∃ σ : Fin t.1 ≃ Fin t'.1, ∀ i : Fin t.1, Iso (t.2 i) (t'.2 (σ i))) :
    Iso (pack (s,t)) (pack (s',t')) := by
  have c (w : Star) (i : ℕ) : childAt false i (pack w) = w.1.2 i ∧ childAt true i (pack w) = w.2.2 i :=
    ⟨congrFun (congrArg (fun v => v.1.2) (unpack_pack w)) i,
      congrFun (congrArg (fun v => v.2.2) (unpack_pack w)) i⟩
  refine .of_children fun b => ?_
  cases b
  · obtain ⟨σ,h⟩ := hs
    refine ⟨σ, fun i => ?_⟩
    change Iso (childAt false i (pack (s,t))) (childAt false (σ i) (pack (s',t')))
    rw [(c _ _).1, (c _ _).1]; exact h i
  · obtain ⟨σ,h⟩ := ht
    refine ⟨σ, fun i => ?_⟩
    change Iso (childAt true i (pack (s,t))) (childAt true (σ i) (pack (s',t')))
    rw [(c _ _).2, (c _ _).2]; exact h i

variable {d : ℝ≥0} {q η : ℝ}

/-- An iterate from constant boundary values does not see the orders. -/
lemma iter_iso (d q η : ℝ) (n : ℕ) (s : Bool) {u v : Env} (h : Iso u v) :
    iter offspring d q η n s u = iter offspring d q η n s v := by
  induction n generalizing s u v with
  | zero => rfl
  | succ n ih =>
    have e (b s : Bool) : branchInput offspring d η b (iter offspring d q η n s) u =
        branchInput offspring d η b (iter offspring d q η n s) v := by
      obtain ⟨σ,k⟩ := h.children b
      unfold branchInput LogRatio.Tree.avg
      rw [← σ.sum_comp]
      simp only [ih s (k _)]
    simp only [iter, step, e]

/-- The iterates from zero converge almost surely to the stationary message. -/
lemma stationary_limit (hd : 0 < (d : ℝ)) (hq : 0 < q) (he : 0 < η) :
    ∀ᵐ z ∂poisson d, Tendsto (fun n => iter offspring d q η n false z) atTop
      (𝓝 (stationary d q η z)) := by
  let X := stationary d q η
  let I := iter offspring d q η
  have L := inputs_law hd hq he
  have eq := stationary_eq hd hq he
  have sandwich (n : ℕ) : ∃ y : Env → ℝ, X =ᵐ[poisson d] y ∧ I n false ≤ y ∧ y ≤ I n true := by
    induction n with
    | zero =>
      refine ⟨fun z => max 0 (min (X z) (1/η)), ?_, fun z => le_max_left _ _,
        fun z => max_le (by change 0 ≤ 1/η; positivity) (min_le_right _ _)⟩
      filter_upwards [eq, L.nonneg, L.bounded hq he] with z ez h b
      rw [min_eq_left (ez.trans_le b), max_eq_right (h.trans_eq ez.symm)]
    | succ n ih =>
      obtain ⟨y, ey, lo, hi⟩ := ih
      have p := (iter_bounds (T := offspring) hd hq he n false).1
      refine ⟨step offspring d q η y y, ?_, step_mono hd hq he p (p.trans lo) lo hi,
        step_mono hd hq he (p.trans lo) p hi lo⟩
      filter_upwards [(stationary_spec hd hq he).2.2, children_ae ey] with z ez ch
      refine ez.trans ?_
      simp only [step, branchInput, LogRatio.Tree.avg, ← fun i => ch false i,
        ← fun i => ch true i, X]
  choose y ey lo hi using sandwich
  obtain ⟨x, _, _, _, lim⟩ := common_limit hd hq he
  filter_upwards [lim, ae_all_iff.mpr ey] with z hz e
  rw [show stationary d q η z = x z from le_antisymm
    (ge_of_tendsto (hz true) (.of_forall fun n => (e n).trans_le (hi n z)))
    (le_of_tendsto (hz false) (.of_forall fun n => (lo n z).trans_eq (e n).symm))]
  exact hz false

/-- The regularized weight has an unordered measurable version. -/
theorem occ_unordered (hd : 0 < (d : ℝ)) (hq : 0 < q) (he : 0 < η) :
    ∃ x : Env → ℝ, Measurable x ∧ x =ᵐ[poisson d] stationary d q η ∧ Unordered (occ d x) := by
  refine ⟨fun u => limsup (fun n => iter offspring d q η n false u) atTop,
    .limsup fun n => measurable_iter d η q n false,
    (stationary_limit hd hq he).mono fun _ h => h.limsup_eq, fun e e' h k => ?_⟩
  simp only [occ, fun n => iter_iso d q η n false h, fun n => iter_iso d q η n false k]

end SparseLaw.Flow
