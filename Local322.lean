/-
Local lemma for Erdős 322. Independent of any Diophantine conjecture.
Jinli, December 2026.
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! The Fermat quartic surface has no point over ℚ₂(i).
We work with the actual quadratic algebra, i² = -1. Even the real component
of a sum of four fourth powers can vanish only for the zero tuple. -/

noncomputable section

namespace QuarticLocal

private def q {R : Type} [CommRing R] (a b : R) : R := a^4 - 6*a^2*b^2 + b^4

private abbrev Z := ZMod 32

private def table : Fin 7 → Z := ![0,16,28,1,9,17,25]

set_option maxHeartbeats 2000000 in
private lemma classify : ∀ a b : Z, ∃ i : Fin 7, q a b = table i := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma no_unit : ∀ a : Z, ∀ i j k : Fin 7,
    q 1 a + table i + table j + table k ≠ 0 := by
  decide +kernel

private lemma nonzero (a b c d : Fin 4 → Z) (j : Fin 4) (hj : a j = 1)
    (he : ∀ i, q (a i) (b i) = q (c i) (d i)) :
    (∑ i, q (c i) (d i)) ≠ 0 := by
  have hu := he j
  rw [hj] at hu
  have hm (i : Fin 4) := classify (c i) (d i)
  obtain ⟨u,hu₀⟩ := hm 0
  obtain ⟨v,hv⟩ := hm 1
  obtain ⟨w,hw⟩ := hm 2
  obtain ⟨t,ht⟩ := hm 3
  rw [Fin.sum_univ_four]
  fin_cases j
  · change q 1 (b 0) = q (c 0) (d 0) at hu
    rw [← hu,hv,hw,ht]
    exact no_unit _ _ _ _
  · change q 1 (b 1) = q (c 1) (d 1) at hu
    rw [← hu,hu₀,hw,ht,add_comm (table u)]
    exact no_unit _ _ _ _
  · change q 1 (b 2) = q (c 2) (d 2) at hu
    rw [← hu,hu₀,hv,ht,add_comm (table u + table v),← add_assoc]
    exact no_unit _ _ _ _
  · change q 1 (b 3) = q (c 3) (d 3) at hu
    rw [← hu,hu₀,hv,hw,add_comm,← add_assoc,← add_assoc]
    exact no_unit _ _ _ _

private theorem no_primitive (a b : Fin 4 → ℤ_[2])
    (j : Fin 4) (hu : a j = 1 ∨ b j = 1) :
    (∑ i, q (a i) (b i)) ≠ 0 := by
  let r : ℤ_[2] →+* Z := PadicInt.toZModPow 5
  intro h
  have he : ∑ i, q (r (a i)) (r (b i)) = 0 := by
    simpa only [q,map_sum,map_add,map_mul,map_pow,map_sub,map_ofNat,map_zero] using
      congrArg r h
  rcases hu with h₁|h₂
  · exact nonzero (r ∘ a) (r ∘ b) _ _ j (by simp [h₁]) (fun _ => rfl) he
  · exact nonzero (r ∘ b) (r ∘ a) _ _ j (by simp [h₂])
      (fun i => by simp only [Function.comp_apply,q]; ring) he

/-- The real-part quartic in eight scalar variables is anisotropic over ℚ₂. -/
theorem anisotropic (a b : Fin 4 → ℚ_[2]) (he : ∑ i, q (a i) (b i) = 0) :
    ∀ i, a i = 0 ∧ b i = 0 := by
  classical
  let S := Finset.univ.image a ∪ Finset.univ.image b
  have ha (i : Fin 4) : a i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hb (i : Fin 4) : b i ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image S (fun x => ‖x‖) ⟨a 0,ha 0⟩
  by_cases hz : t = 0
  · subst t
    intro i
    exact ⟨norm_le_zero_iff.mp (by simpa using hmax _ (ha i)),
      norm_le_zero_iff.mp (by simpa using hmax _ (hb i))⟩
  have small (x : ℚ_[2]) (hx : x ∈ S) : ‖x / t‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr hz)]
    exact hmax _ hx
  let A : Fin 4 → ℤ_[2] := fun i => ⟨a i / t,small _ (ha i)⟩
  let B : Fin 4 → ℤ_[2] := fun i => ⟨b i / t,small _ (hb i)⟩
  have unit : ∃ j, A j = 1 ∨ B j = 1 := by
    rcases Finset.mem_union.mp ht with h|h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      refine ⟨j,Or.inl (PadicInt.ext ?_)⟩
      change a j / t = 1
      rw [hj,div_self hz]
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      refine ⟨j,Or.inr (PadicInt.ext ?_)⟩
      change b j / t = 1
      rw [hj,div_self hz]
  obtain ⟨j,hj⟩ := unit
  exfalso
  apply no_primitive A B j hj
  apply PadicInt.ext
  have scale (i : Fin 4) : (q (A i) (B i) : ℤ_[2]) = q (a i) (b i) / t^4 := by
    change (a i/t)^4 - 6*(a i/t)^2*(b i/t)^2 + (b i/t)^4 = (a i^4 - 6*(a i)^2*(b i)^2 + b i^4) / t^4
    field_simp
  rw [Fin.sum_univ_four] at he
  rw [Fin.sum_univ_four,PadicInt.coe_add,PadicInt.coe_add,PadicInt.coe_add,
    scale,scale,scale,scale,PadicInt.coe_zero,← add_div,← add_div,← add_div,
    he,zero_div]

/-- Coordinates a + bi, with i² = -1. -/
abbrev K := QuadraticAlgebra ℚ_[2] (-1) 0

theorem fermat_four (x : Fin 4 → K) (h : ∑ i, x i ^ 4 = 0) : ∀ i, x i = 0 := by
  have re_quad (z : K) : (z^4).re = q z.re z.im := by
    rw [show z^4 = (z*z)*(z*z) by ring]
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,q]
    ring
  rw [Fin.sum_univ_four] at h
  have he := congrArg QuadraticAlgebra.re h
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_zero,re_quad] at he
  have ha := anisotropic (fun i => (x i).re) (fun i => (x i).im)
    (by rw [Fin.sum_univ_four]; exact he)
  exact fun i => QuadraticAlgebra.ext (ha i).1 (ha i).2

end QuarticLocal

#print axioms QuarticLocal.fermat_four
