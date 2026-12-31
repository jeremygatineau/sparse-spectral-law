module

public import SparseLaw.Slope.CornerEnergy

@[expose] public section


/-! # Changes of the two scalar means -/
open MeasureTheory Set Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Survival.Corner

def cost (M : ℝ) := 16*M^2
def large (M : ℝ) := 80*M*cost M

namespace Coupled
open Shared
variable {d : ℝ≥0} {D M : ℝ} {T : Bool → Trial d D} (C : Coupled T)

def row (i : Bool) (z : Vec × Vec) := z.1 i * z.2 i

lemma product_rms (b : Bounds T M) (i : Bool) :
    RMS C.pair (row i) M := by
  have a := (C.v_rms b i).product (C.v_rms b i)
  rw [Real.mul_self_sqrt (zero_le_one.trans b.one)] at a
  exact a

lemma product_gap (b : Bounds T M) :
    RMS C.pair (fun v => row true v - row false v) (2*√M*C.a) := by
  have a := ((C.v_rms b true).product C.dist).add (C.dist.product (C.v_rms b false))
  rw [show (fun v => row true v - row false v) =
    (fun v => v.1 true * Δ v.2 + Δ v.1 * v.2 false) by funext v; simp only [row,delta]; ring,
    show 2*√M*C.a = √M*C.a + C.a*√M by ring]
  exact a

lemma readback (i : Bool) (f : ℝ × ℝ → ℝ) (m : Measurable f) :
    (∫ v, f (v.1 i,v.2 i) ∂C.pair) = ∫ x, f x ∂(T i).V.law.prod (T i).V.law := by
  have n := (observe_cont i).measurable
  rw [← C.v,Measure.map_prod_map _ _ n n,integral_map (n.prodMap n).aemeasurable m.aestronglyMeasurable]
  rfl

lemma scalar (b : Bounds T M) :
    |(T true).lambda-(T false).lambda| ≤ cost M*(C.a+B T+h T) ∧
    |(T true).theta-(T false).theta| ≤ cost M*(C.a+B T+h T) := by
  let R := lead T*C.a + 8*M*(s d*h T+B T+z T*C.a)
  have m := b.one
  have n := zero_le_one.trans m
  have p := C.ap
  have v := bp T
  have i := hp T
  have g := C.gap_rms b
  have r : 0 ≤ R := g.pos
  have j : R ≤ 2*C.a + 8*M*(h T+B T+C.a) := by
    refine add_le_add (mul_le_mul_of_nonneg_right (lead_bound T) p)
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ le_rfl) ?_) (by positivity))
    · exact mul_le_of_le_one_left i (Trial.sl (T true).hd)
    · exact mul_le_of_le_one_left p b.small
  have t : M*R + 4*M*C.a ≤ cost M*(C.a+B T+h T) := by
    have a := mul_le_mul_of_nonneg_right (show M ≤ M^2 by nlinarith) p
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left j n,a,mul_nonneg n p,
      mul_nonneg (sq_nonneg M) v,mul_nonneg (sq_nonneg M) i]
  have sq := Real.sq_sqrt n
  constructor
  · have e (i : Bool) : (T i).lambda = ∫ v, row i v * out T i v ∂C.pair :=
      (C.readback i _ ((measurable_fst.mul measurable_snd).mul (T i).mf)).symm
    rw [e,e]
    exact (RMS.difference (C.product_rms b false) (C.product_rms b true)
      (C.out_rms b false) (C.out_rms b true) (C.product_gap b) g).trans
      ((show M*R + 2*√M*C.a*(2*√M) = M*R + 4*M*C.a by
        linarith only [congrArg (· * C.a) sq]).le.trans t)
  · have e (i : Bool) : (T i).theta = ∫ v, v.1 i * out T i v ∂C.pair :=
      (C.readback i _ (measurable_fst.mul (T i).mf)).symm
    have s : √M ≤ M := Real.sqrt_le_iff.mpr ⟨n,by nlinarith⟩
    rw [e,e]
    refine (RMS.difference (C.v_rms b false).fst (C.v_rms b true).fst
      (C.out_rms b false) (C.out_rms b true) C.dist.fst g).trans (le_trans ?_ t)
    change √M*R + C.a*(2*√M) ≤ _
    linarith only [mul_le_mul_of_nonneg_right s r,mul_le_mul_of_nonneg_right s p,mul_nonneg n p]

end Coupled
end SparseLaw.Slope.Survival.Corner
