module

public import SparseLaw.Slope.TaylorLawNodes

@[expose] public section


/-! # Anchored differences as signed probability contrasts

The same two endpoint measures and the same scalar work for every
affine readout. Thus a fixed divided difference is a valid insertion
in any of the mixed estimates, with its actual completed norm. -/
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace SparseLaw.Slope.LogInsert.Nodes
open Weak

def AffineRead (g : LogProb → ℝ) := ∀ P Q : LogProb, ∀ t ∈ Icc (0:ℝ) 1,
  g (P.blend Q t) = (1-t)*g P + t*g Q

def markLaw (n : ℕ) (P : LogProb) := centre n P.law

lemma mark_blend (n : ℕ) (P Q : LogProb) {t : ℝ} (p : t ∈ Icc (0:ℝ) 1) :
    markLaw n (P.blend Q t) = (1-t) • markLaw n P + t • markLaw n Q := by
  have i := (point_int n P.moment).smul_measure (ENNReal.ofReal_ne_top (r := 1-t))
  have j := (point_int n Q.moment).smul_measure (ENNReal.ofReal_ne_top (r := t))
  rw [markLaw,P.blend_law Q p,centre,integral_add_measure i j,integral_smul_measure,
    integral_smul_measure,ENNReal.toReal_ofReal p.1,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2)]
  rfl

lemma mark_affine {n : ℕ} (f : UnitTest n) : AffineRead (fun P => eval f (markLaw n P)) := by
  intro P Q t p
  dsimp
  rw [mark_blend n P Q p,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

def Represents (A : (LogProb → ℝ) → ℝ) :=
  ∃ (c : ℝ) (P Q : LogProb), 0 ≤ c ∧ ∀ g, AffineRead g → A g = c * (g Q - g P)

lemma Represents.scale {A : (LogProb → ℝ) → ℝ} (h : Represents A) (t : ℝ) :
    Represents (fun g => t * A g) := by
  obtain ⟨c,P,Q,_,e⟩ := h
  rcases le_total 0 (t*c) with l|l
  · exact ⟨_,P,Q,l,fun g a => by dsimp; rw [e g a,mul_assoc]⟩
  exact ⟨_,Q,P,neg_nonneg.mpr l,fun g a => by dsimp; rw [e g a]; ring⟩

lemma Represents.sub {A B : (LogProb → ℝ) → ℝ} (h : Represents A) (j : Represents B) :
    Represents (fun g => A g - B g) := by
  obtain ⟨a,P,Q,p,e⟩ := h
  obtain ⟨b,U,V,q,d⟩ := j
  rcases (add_nonneg p q).eq_or_lt with l|l
  · have i : a = 0 := by linarith
    have k : b = 0 := by linarith
    exact ⟨0,P,P,le_rfl,fun g z => by simp [e g z,d g z,i,k]⟩
  have t : b/(a+b) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg q l.le,(div_le_one l).mpr (by linarith)⟩
  refine ⟨a+b,P.blend V (b/(a+b)),Q.blend U (b/(a+b)),l.le,fun g z => ?_⟩
  dsimp
  rw [e g z,d g z,z _ _ _ t,z _ _ _ t]
  field_simp
  ring

lemma Represents.dd {F : ℝ → (LogProb → ℝ) → ℝ} (h : ∀ y, Represents (F y))
    (xs : List ℝ) (x : ℝ) : Represents (fun g => Nodes.dd xs (fun y => F y g) x) := by
  induction xs generalizing F with
  | nil => exact h x
  | cons a xs ih =>
    exact ih (F := fun y g => (y-a)⁻¹ * (F y g-F a g))
      (fun y => ((h y).sub (h a)).scale _)

lemma contrast (P : ℝ → LogProb) (a : ℝ) (xs : List ℝ) (x : ℝ) :
    ∃ (c : ℝ) (U V : LogProb), 0 ≤ c ∧
      (∀ g, AffineRead g → dd (a::xs) (fun y => g (P y)) x = c * (g V - g U)) ∧
      ∀ n, dd (a::xs) (fun y => markLaw n (P y)) x = c • (U.pair V).delta n := by
  have h (y : ℝ) : Represents (fun g => g (P y) - g (P a)) :=
    ⟨1,P a,P y,zero_le_one,fun g _ => (one_mul _).symm⟩
  obtain ⟨c,U,V,p,e⟩ := Represents.dd (fun y => (h y).scale (y-a)⁻¹) xs x
  have b (g : LogProb → ℝ) (l : AffineRead g) :
      dd (a::xs) (fun y => g (P y)) x = c * (g V - g U) := e g l
  refine ⟨c,U,V,p,b,fun n => ?_⟩
  apply Weak.ext
  intro f
  have z := b _ (mark_affine f)
  rw [dd_map] at z
  rw [map_smul,LogPair.delta,map_sub]
  exact z

end SparseLaw.Slope.LogInsert.Nodes
