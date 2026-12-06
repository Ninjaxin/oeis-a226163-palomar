/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Tactic

/-!
# Determinant of Legendre symbol matrix with factorial shifts (OEIS A226163)

Complete Lean 4 proof of Zhi-Wei Sun's conjecture on [OEIS A226163](https://oeis.org/A226163),
matching `Challenge.lean` (copied verbatim from `google-deepmind/formal-conjectures`,
`FormalConjectures/OEIS/226163.lean` at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`).
-/

@[expose] public section

namespace OeisA226163

open Matrix

/-- The $(p-1)/2$-by-$(p-1)/2$ matrix with $(i,j)$-entry being the Jacobi symbol
$\left(\frac{i^2 - \left(\frac{p-1}{2}\right)! j}{p}\right)$ for $1 \le i, j \le (p-1)/2$. -/
def legendreMatrix (p : ℕ) : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  let m : ℕ := (p - 1) / 2
  let C : ℤ := m.factorial
  fun i j =>
    let i' : ℤ := i.val + 1
    let j' : ℤ := j.val + 1
    jacobiSym (i' * i' - C * j') p

/-- Determinant of `legendreMatrix` for the $n$-th prime $p_n$. -/
noncomputable def a (n : ℕ) : ℤ :=
  (legendreMatrix (Nat.nth Nat.Prime (n - 1))).det

private lemma det_skew_symm_split_eq_zero {m : ℕ}
    (S₀ S₁ : Matrix (Fin m) (Fin m) ℚ)
    (hS₀ : S₀ᵀ = -S₀) (hS₁ : S₁ᵀ = S₁) (hcomm : S₀ * S₁ = S₁ * S₀)
    (U : Finset (Fin m)) (hU : Odd U.card) :
    (Matrix.of fun i j : Fin m => if j ∈ U then S₀ i j else S₁ i j).det = 0 := by
  let Mpoly : Matrix (Fin m) (Fin m) (Polynomial ℚ) :=
    Matrix.of fun i j =>
      if j ∈ U then Polynomial.C (S₀ i j)
      else Polynomial.C (S₁ i j) + if i = j then Polynomial.X else 0
  let p : Polynomial ℚ := Mpoly.det
  let q : Polynomial ℚ := (-S₁).charpoly
  have hq_eval : ∀ t : ℚ, q.eval t = (S₁ + t • (1 : Matrix (Fin m) (Fin m) ℚ)).det := by
    intro t
    have hmap : (-S₁).charmatrix.map (Polynomial.evalRingHom t) =
        S₁ + t • (1 : Matrix (Fin m) (Fin m) ℚ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.charmatrix_apply_eq, add_comm]
      · simp [Matrix.charmatrix_apply_ne (-S₁) i j hij, Matrix.one_apply_ne hij]
    have hdet := (Polynomial.evalRingHom t).map_det (-S₁).charmatrix
    rw [RingHom.mapMatrix_apply, hmap] at hdet
    exact hdet
  have hp_eval : ∀ t : ℚ,
      p.eval t = (Matrix.of fun i j : Fin m =>
        if j ∈ U then S₀ i j else (S₁ + t • (1 : Matrix (Fin m) (Fin m) ℚ)) i j).det := by
    intro t
    have hmap : Mpoly.map (Polynomial.evalRingHom t) =
        Matrix.of fun i j : Fin m =>
          if j ∈ U then S₀ i j else (S₁ + t • (1 : Matrix (Fin m) (Fin m) ℚ)) i j := by
      ext i j
      by_cases hj : j ∈ U
      · simp [Mpoly, hj]
      · by_cases hij : i = j
        · subst hij; simp [Mpoly, hj]
        · simp [Mpoly, hj, hij, Matrix.one_apply_ne hij]
    have hdet := (Polynomial.evalRingHom t).map_det Mpoly
    rw [RingHom.mapMatrix_apply, hmap] at hdet
    exact hdet
  have hpq_root : ∀ t : ℚ, (p * q).eval t = 0 := by
    intro t
    rw [Polynomial.eval_mul]
    by_cases hqt : q.eval t = 0
    · simp [hqt]
    · suffices hpt : p.eval t = 0 by simp [hpt]
      rw [hp_eval t]
      set T : Matrix (Fin m) (Fin m) ℚ := S₁ + t • (1 : Matrix (Fin m) (Fin m) ℚ)
      have hTdet : T.det ≠ 0 := by rwa [← hq_eval t]
      have hTunit : IsUnit T.det := isUnit_iff_ne_zero.mpr hTdet
      have hT_symm : Tᵀ = T := by
        simp [T, Matrix.transpose_add, Matrix.transpose_smul, hS₁]
      have hTinv_symm : T⁻¹ᵀ = T⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hT_symm]
      have hT_comm : T * S₀ = S₀ * T := by
        simp [T, add_mul, mul_add, hcomm]
      have hTinv_comm : T⁻¹ * S₀ = S₀ * T⁻¹ := by
        calc T⁻¹ * S₀ = T⁻¹ * S₀ * 1 := by rw [Matrix.mul_one]
          _ = T⁻¹ * S₀ * (T * T⁻¹) := by rw [Matrix.mul_nonsing_inv T hTunit]
          _ = T⁻¹ * (S₀ * T) * T⁻¹ := by simp [Matrix.mul_assoc]
          _ = T⁻¹ * (T * S₀) * T⁻¹ := by rw [hT_comm]
          _ = (T⁻¹ * T) * S₀ * T⁻¹ := by simp [Matrix.mul_assoc]
          _ = 1 * S₀ * T⁻¹ := by rw [Matrix.nonsing_inv_mul T hTunit]
          _ = S₀ * T⁻¹ := by rw [Matrix.one_mul]
      set A : Matrix (Fin m) (Fin m) ℚ := T⁻¹ * S₀
      have hA_skew : Aᵀ = -A := by
        dsimp only [A]
        rw [Matrix.transpose_mul, hS₀, hTinv_symm, Matrix.neg_mul, ← hTinv_comm]
      set Mt : Matrix (Fin m) (Fin m) ℚ :=
        Matrix.of fun i j => if j ∈ U then S₀ i j else T i j
      let P : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal fun j => if j ∈ U then 1 else 0
      let Q : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal fun j => if j ∈ U then 0 else 1
      have hMt_eq : Mt = S₀ * P + T * Q := by
        ext i j
        by_cases hj : j ∈ U <;> simp [Mt, P, Q, Matrix.mul_diagonal, hj]
      have hprod : T⁻¹ * Mt = A * P + Q := by
        rw [hMt_eq, mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul T hTunit, Matrix.one_mul]
      let e : {j : Fin m // j ∈ U} ⊕ {j : Fin m // j ∉ U} ≃ Fin m :=
        Equiv.sumCompl (· ∈ U)
      let AUU : Matrix {j : Fin m // j ∈ U} {j : Fin m // j ∈ U} ℚ :=
        fun i j => A i.val j.val
      let AUcU : Matrix {j : Fin m // j ∉ U} {j : Fin m // j ∈ U} ℚ :=
        fun i j => A i.val j.val
      have hblocks : (T⁻¹ * Mt).submatrix e e = Matrix.fromBlocks AUU 0 AUcU 1 := by
        rw [hprod]
        ext i j
        cases i with
        | inl i =>
          cases j with
          | inl j =>
            simp [e, P, Q, AUU, Matrix.mul_diagonal, Matrix.diagonal_apply, j.2]
            rfl
          | inr j =>
            have hne : i.val ≠ j.val := fun h => j.2 (h ▸ i.2)
            simp [e, P, Q, Matrix.mul_diagonal, j.2, hne]
        | inr i =>
          cases j with
          | inl j =>
            have hne : i.val ≠ j.val := fun h => i.2 (h ▸ j.2)
            simp [e, P, Q, AUcU, Matrix.mul_diagonal, j.2, hne]
            rfl
          | inr j =>
            by_cases hij : i = j
            · subst hij; simp [e, P, Q, Matrix.mul_diagonal, i.2]
            · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
              simp [e, P, Q, Matrix.mul_diagonal, j.2, hne, Matrix.one_apply_ne hij]
      have hAUU_skew : AUUᵀ = -AUU := by
        ext i j
        exact congrFun (congrFun hA_skew i.val) j.val
      have hAUU_det : AUU.det = 0 := by
        have h1 : AUU.det = (-AUU).det := by rw [← hAUU_skew, Matrix.det_transpose]
        rw [Matrix.det_neg, Fintype.card_coe, hU.neg_one_pow] at h1
        linarith
      have hTinvMt_det : (T⁻¹ * Mt).det = 0 := by
        rw [← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks_zero₁₂,
          hAUU_det, zero_mul]
      rw [Matrix.det_mul] at hTinvMt_det
      have hTinv_det_ne : T⁻¹.det ≠ 0 := by
        intro h0
        have h1 := Matrix.det_nonsing_inv_mul_det T hTunit
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      exact (mul_eq_zero.mp hTinvMt_det).resolve_left hTinv_det_ne
  have hpq_zero : p * q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot (p * q) ?_
    have huniv : {x : ℚ | (p * q).IsRoot x} = Set.univ := by
      ext t
      exact ⟨fun _ => trivial, fun _ => hpq_root t⟩
    rw [huniv]
    exact Set.infinite_univ
  have hq_ne : q ≠ 0 := (Matrix.charpoly_monic (-S₁)).ne_zero
  have hp_zero : p = 0 := (mul_eq_zero.mp hpq_zero).resolve_right hq_ne
  have h0 := hp_eval 0
  rw [hp_zero, Polynomial.eval_zero] at h0
  simpa using h0.symm

private lemma val_finRotate {m : ℕ} (k : Fin m) :
    (finRotate m k).val = if k.val + 1 = m then 0 else k.val + 1 := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ n =>
    rw [coe_finRotate]
    by_cases h : k = Fin.last n
    · simp [h]
    · have hne : k.val ≠ n := fun heq => h (Fin.ext (by simpa [Fin.val_last] using heq))
      simp [h, hne]

private lemma prod_range_succ_eq_factorial {R : Type*} [CommSemiring R] (n : ℕ) :
    ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : R) = (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma half_fac_sq {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = (-1 : ZMod p) ^ ((p - 1) / 2 + 1) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  set m := (p - 1) / 2
  have hm2 : 2 * m = p - 1 := by omega
  have hwilson : ((2 * m).factorial : ZMod p) = -1 := by
    rw [hm2]
    exact ZMod.wilsons_lemma p
  have hsplit : ((2 * m).factorial : ZMod p) =
      (m.factorial : ZMod p) * ((-1 : ZMod p) ^ m * (m.factorial : ZMod p)) := by
    rw [← prod_range_succ_eq_factorial (2 * m), two_mul, Finset.prod_range_add,
      prod_range_succ_eq_factorial m]
    congr 1
    have href : ∏ k ∈ Finset.range m, ((m + k + 1 : ℕ) : ZMod p) =
        ∏ k ∈ Finset.range m, (-((k + 1 : ℕ) : ZMod p)) := by
      have hperm : ∏ k ∈ Finset.range m, ((m + k + 1 : ℕ) : ZMod p) =
          ∏ k ∈ Finset.range m, ((m + (m - 1 - k) + 1 : ℕ) : ZMod p) := by
        refine Finset.prod_bij (fun k _ => m - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
        · intro b hb; rw [Finset.mem_range] at hb
          exact ⟨m - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_range] at hk; congr 1; omega
      rw [hperm]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hadd : (m + (m - 1 - k) + 1) + (k + 1) = p := by omega
      have hcast : ((m + (m - 1 - k) + 1 : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
        simpa only [Nat.cast_add] using congrArg ((↑) : ℕ → ZMod p) hadd
      rw [ZMod.natCast_self] at hcast
      exact eq_neg_of_add_eq_zero_left hcast
    rw [href, Finset.prod_neg, Finset.card_range, prod_range_succ_eq_factorial m]
  rw [hsplit] at hwilson
  have h1 : (m.factorial : ZMod p) ^ 2 * (-1 : ZMod p) ^ m = -1 := by
    linear_combination hwilson
  have h2 := congrArg (· * (-1 : ZMod p) ^ m) h1
  have hsq1 : (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (m.factorial : ZMod p) ^ 2
      = (m.factorial : ZMod p) ^ 2 * ((-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m) := by
          rw [hsq1, mul_one]
    _ = ((m.factorial : ZMod p) ^ 2 * (-1 : ZMod p) ^ m) * (-1 : ZMod p) ^ m := by ring
    _ = -1 * (-1 : ZMod p) ^ m := h2
    _ = (-1 : ZMod p) ^ (m + 1) := by rw [pow_succ']

private lemma half_fac_ne_zero {p : ℕ} [Fact p.Prime] :
    (((p - 1) / 2).factorial : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  intro h0
  have hdvd : p ∣ ((p - 1) / 2).factorial := (ZMod.natCast_eq_zero_iff _ p).mp h0
  have hle := (hp.dvd_factorial).mp hdvd
  omega

private lemma sq_fin_inj {p : ℕ} [Fact p.Prime] :
    Function.Injective (fun i : Fin ((p - 1) / 2) => ((i.val + 1 : ℕ) : ZMod p) ^ 2) := by
  intro i j hij
  have hdiff : (((i.val + 1 : ℕ) : ZMod p) - ((j.val + 1 : ℕ) : ZMod p)) *
      (((i.val + 1 : ℕ) : ZMod p) + ((j.val + 1 : ℕ) : ZMod p)) = 0 := by
    linear_combination hij
  rcases mul_eq_zero.mp hdiff with hsub | hadd
  · have heq : ((i.val + 1 : ℕ) : ZMod p) = ((j.val + 1 : ℕ) : ZMod p) := sub_eq_zero.mp hsub
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  · have hsum : (((i.val + 1) + (j.val + 1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add]; exact hadd
    have hdvd : p ∣ (i.val + 1) + (j.val + 1) := (ZMod.natCast_eq_zero_iff _ p).mp hsum
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma exists_sq_fin_of_isSquare {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    {x : ZMod p} (hx0 : x ≠ 0) (hxsq : IsSquare x) :
    ∃ i : Fin ((p - 1) / 2), ((i.val + 1 : ℕ) : ZMod p) ^ 2 = x := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  rcases hxsq with ⟨u, rfl⟩
  have hu0 : u ≠ 0 := fun h => hx0 (by simp [h])
  have huval_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h => hu0 (by
    rw [← ZMod.natCast_zmod_val u, h]; simp))
  have huval_lt : u.val < p := u.val_lt
  by_cases hle : u.val ≤ (p - 1) / 2
  · refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
    have h1 : u.val - 1 + 1 = u.val := by omega
    rw [h1, ZMod.natCast_zmod_val, sq]
  · refine ⟨⟨p - u.val - 1, by omega⟩, ?_⟩
    have h1 : (p - u.val - 1 + 1) + u.val = p := by omega
    have hcast : ((p - u.val - 1 + 1 : ℕ) : ZMod p) + (u.val : ZMod p) = (p : ZMod p) := by
      simpa only [Nat.cast_add] using congrArg ((↑) : ℕ → ZMod p) h1
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val] at hcast
    have hneg : ((p - u.val - 1 + 1 : ℕ) : ZMod p) = -u := eq_neg_of_add_eq_zero_left hcast
    rw [hneg]
    ring

private lemma det_legendreMatrix_ne_zero_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) : (legendreMatrix p).det ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hodd : p ≠ 2 := by omega
  set m := (p - 1) / 2
  have hm_even : m % 2 = 0 := by omega
  have hm_pos : 0 < m := by omega
  have hp_div : p / 2 = m := by omega
  set C : ZMod p := (m.factorial : ZMod p)
  have hC_ne : C ≠ 0 := half_fac_ne_zero
  set M' : Matrix (Fin m) (Fin m) (ZMod p) := (legendreMatrix p).map (Int.castRingHom (ZMod p))
  suffices hM'_ne : M'.det ≠ 0 by
    intro h0
    apply hM'_ne
    have hmap := (Int.castRingHom (ZMod p)).map_det (legendreMatrix p)
    rw [h0, map_zero] at hmap
    exact hmap.symm
  let sqv : Fin m → ZMod p := fun i => ((i.val + 1 : ℕ) : ZMod p) ^ 2
  let v : Fin m → ZMod p := fun j => ((j.val + 1 : ℕ) : ZMod p)
  have hM'_entry : ∀ i j : Fin m, M' i j = (sqv i - C * v j) ^ m := by
    intro i j
    change (jacobiSym (((i.val + 1 : ℤ) * (i.val + 1 : ℤ)) - (m.factorial : ℤ) * (j.val + 1 : ℤ)) p :
        ZMod p) = (sqv i - C * v j) ^ m
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, hp_div]
    congr 1
    dsimp only [sqv, v, C]
    push_cast
    ring
  let d : Fin m → ZMod p := fun t =>
    if t.val = 0 then 1 else (-C) ^ (m - t.val) * (m.choose t.val : ZMod p)
  let W : Matrix (Fin m) (Fin m) (ZMod p) := Matrix.of fun t j =>
    if t.val = 0 then 1 + (-C) ^ m * (v j) ^ m else (v j) ^ (m - t.val)
  have hfac : M' = Matrix.vandermonde sqv * Matrix.diagonal d * W := by
    ext i j
    rw [hM'_entry i j]
    have hsq_pow : (sqv i) ^ m = 1 := by
      dsimp only [sqv]
      rw [← pow_mul, show 2 * m = p - 1 by omega]
      have hi_ne : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact ZMod.pow_card_sub_one_eq_one hi_ne
    have hbin : (sqv i - C * v j) ^ m =
        (∑ t ∈ Finset.range m, (sqv i) ^ t * (-C * v j) ^ (m - t) * (m.choose t : ZMod p)) + 1 := by
      rw [sub_eq_add_neg, add_pow, Finset.sum_range_succ]
      simp [hsq_pow]
    rw [hbin, Matrix.mul_apply]
    have hsum_fin : ∑ t : Fin m, (Matrix.vandermonde sqv * Matrix.diagonal d) i t * W t j =
        (∑ t : Fin m, (sqv i) ^ t.val * (-C * v j) ^ (m - t.val) * (m.choose t.val : ZMod p)) + 1 := by
      have h0mem : (⟨0, hm_pos⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
      have hterm0 : (Matrix.vandermonde sqv * Matrix.diagonal d) i ⟨0, hm_pos⟩ * W ⟨0, hm_pos⟩ j =
          (sqv i) ^ 0 * (-C * v j) ^ (m - 0) * (m.choose 0 : ZMod p) + 1 := by
        simp [Matrix.mul_diagonal, Matrix.vandermonde_apply, d, W]
        ring
      have hrest : ∀ t ∈ Finset.univ.erase (⟨0, hm_pos⟩ : Fin m),
          (Matrix.vandermonde sqv * Matrix.diagonal d) i t * W t j =
            (sqv i) ^ t.val * (-C * v j) ^ (m - t.val) * (m.choose t.val : ZMod p) := by
        intro t ht
        have ht0 : t.val ≠ 0 := by
          intro h; exact (Finset.mem_erase.mp ht).1 (Fin.ext h)
        simp [Matrix.mul_diagonal, Matrix.vandermonde_apply, d, W, ht0]
        ring
      rw [hterm0, Finset.sum_congr rfl hrest]
      ring
    rw [hsum_fin, Fin.sum_univ_eq_sum_range
      (fun t => (sqv i) ^ t * (-C * v j) ^ (m - t) * (m.choose t : ZMod p)) m]
  rw [hfac, Matrix.det_mul, Matrix.det_mul]
  have hVsq_ne : (Matrix.vandermonde sqv).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr sq_fin_inj
  have hd_ne : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro t _
    by_cases ht0 : t.val = 0
    · simp [d, ht0]
    · simp only [d, ht0, ↓reduceIte]
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hC_ne)) ?_
      intro hch
      have hdvd : p ∣ m.choose t.val := (ZMod.natCast_eq_zero_iff _ p).mp hch
      have hmul := Nat.choose_mul_factorial_mul_factorial (le_of_lt t.isLt)
      have hdvd_fac : p ∣ m.factorial := by
        rw [← hmul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hle := (hp.dvd_factorial).mp hdvd_fac
      omega
  have hW_ne : W.det ≠ 0 := by
    let φfun : Fin m → Fin m := fun k =>
      if h : k.val = 0 then ⟨0, hm_pos⟩ else ⟨m - k.val, by omega⟩
    have hφ_inv : Function.LeftInverse φfun φfun := by
      intro k
      by_cases hk : k.val = 0
      · ext; simp [φfun, hk]
      · have hne : m - k.val ≠ 0 := by omega
        ext; simp [φfun, hk, hne]; omega
    let φ : Equiv.Perm (Fin m) := ⟨φfun, φfun, hφ_inv, hφ_inv⟩
    let U : Matrix (Fin m) (Fin m) (ZMod p) := W.submatrix φ id
    suffices hU_ne : U.det ≠ 0 by
      intro hW0
      apply hU_ne
      dsimp only [U]
      rw [Matrix.det_permute, hW0, mul_zero]
    let Vt : Matrix (Fin m) (Fin m) (ZMod p) := (Matrix.vandermonde v)ᵀ
    have hU_eq : U = Vt.updateRow ⟨0, hm_pos⟩ (fun j => 1 + (-C) ^ m * (v j) ^ m) := by
      ext k j
      by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, hm_pos⟩ := Fin.ext hk
        subst hk0
        simp [U, φ, φfun, W]
      · have hk0 : k ≠ ⟨0, hm_pos⟩ := fun h => hk (congrArg Fin.val h)
        have hmk0 : m - k.val ≠ 0 := by omega
        simp [U, φ, φfun, W, Vt, Matrix.vandermonde_apply, hk, hk0, hmk0]
        congr 1; omega
    have hU_det : U.det = (1 - C ^ (m + 1)) * (Matrix.vandermonde v).det := by
      rw [hU_eq]
      have hadd : (fun j : Fin m => 1 + (-C) ^ m * (v j) ^ m) =
          (fun _ : Fin m => (1 : ZMod p)) + ((-C) ^ m) • (fun j : Fin m => (v j) ^ m) := by
        ext j; simp
      rw [hadd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
      have h1 : Vt.updateRow ⟨0, hm_pos⟩ (fun _ => (1 : ZMod p)) = Vt := by
        ext k j
        by_cases hk : k = ⟨0, hm_pos⟩
        · subst hk; simp [Vt, Matrix.vandermonde_apply]
        · simp [hk]
      rw [h1]
      set U₂ : Matrix (Fin m) (Fin m) (ZMod p) :=
        Vt.updateRow ⟨0, hm_pos⟩ (fun j => (v j) ^ m)
      have hrot : U₂.submatrix (finRotate m) id =
          Matrix.of (fun k j => v j * Vt k j) := by
        ext k j
        simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, U₂, Vt,
          Matrix.transpose_apply, Matrix.vandermonde_apply]
        by_cases hlast : k.val + 1 = m
        · have hrot0 : finRotate m k = ⟨0, hm_pos⟩ :=
            Fin.ext (by rw [val_finRotate]; simp [hlast])
          rw [hrot0, Matrix.updateRow_self, ← pow_succ', hlast]
        · have hrot_val : (finRotate m k).val = k.val + 1 := by
            rw [val_finRotate]; simp [hlast]
          have hrot_ne : finRotate m k ≠ ⟨0, hm_pos⟩ := by
            intro h
            have hv := congrArg Fin.val h
            change (finRotate m k).val = 0 at hv
            omega
          rw [Matrix.updateRow_ne hrot_ne, Matrix.transpose_apply, Matrix.vandermonde_apply,
            hrot_val, pow_succ']
      have hdet_rot := congrArg Matrix.det hrot
      rw [Matrix.det_permute, Matrix.det_mul_row, sign_finRotate] at hdet_rot
      have hprod_v : ∏ j : Fin m, v j = C := by
        dsimp only [v, C]
        rw [Fin.prod_univ_eq_prod_range (fun k => ((k + 1 : ℕ) : ZMod p)) m,
          prod_range_succ_eq_factorial m]
      have hsign_odd : (((-1 : ℤˣ) ^ (m - 1) : ℤˣ) : ZMod p) = -1 := by
        push_cast
        exact (Nat.odd_iff.mpr (by omega : (m - 1) % 2 = 1)).neg_one_pow
      rw [hprod_v, hsign_odd] at hdet_rot
      have hU₂_det : U₂.det = -C * Vt.det := by
        linear_combination -hdet_rot
      have hCm : (-C) ^ m = C ^ m := by
        rw [neg_pow, (Nat.even_iff.mpr hm_even).neg_one_pow, one_mul]
      rw [hU₂_det, hCm]
      dsimp only [Vt]
      rw [Matrix.det_transpose, pow_succ]
      ring
    rw [hU_det]
    have hVv_ne : (Matrix.vandermonde v).det ≠ 0 := by
      refine Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij => ?_
      have hval := congrArg ZMod.val hij
      dsimp only [v] at hval
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    have h1mC : (1 : ZMod p) - C ^ (m + 1) ≠ 0 := by
      intro h0
      have hCeq1 : C ^ (m + 1) = 1 := (sub_eq_zero.mp h0).symm
      have hCsq : C ^ 2 = -1 := by
        have h := half_fac_sq (p := p) hodd
        rw [(Nat.odd_iff.mpr (by omega : (m + 1) % 2 = 1)).neg_one_pow] at h
        exact h
      have hsq_eq : (C ^ (m + 1)) ^ 2 = -1 := by
        rw [← pow_mul, show (m + 1) * 2 = 2 * (m + 1) by ring, pow_mul, hCsq]
        exact (Nat.odd_iff.mpr (by omega : (m + 1) % 2 = 1)).neg_one_pow
      rw [hCeq1, one_pow] at hsq_eq
      have h2zero : (2 : ZMod p) = 0 := by linear_combination hsq_eq
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    exact mul_ne_zero h1mC hVv_ne
  exact mul_ne_zero (mul_ne_zero hVsq_ne hd_ne) hW_ne

private lemma det_legendreMatrix_eq_zero_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) : (legendreMatrix p).det = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : p ≠ 2 := by omega
  set m := (p - 1) / 2
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  set C : ZMod p := (m.factorial : ZMod p)
  have hC_ne : C ≠ 0 := half_fac_ne_zero
  let χ := quadraticChar (ZMod p)
  have hχ_neg1 : χ (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (mt ZMod.exists_sq_eq_neg_one_iff.mp (by omega))
  let sqv : Fin m → ZMod p := fun i => ((i.val + 1 : ℕ) : ZMod p) ^ 2
  have hsqv_ne : ∀ i : Fin m, sqv i ≠ 0 := by
    intro i h0
    have hi0 : ((i.val + 1 : ℕ) : ZMod p) = 0 := sq_eq_zero_iff.mp h0
    have hdvd := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp hi0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hχ_sqv : ∀ i : Fin m, χ (sqv i) = 1 := fun i => by
    have hi_ne : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := fun h => hsqv_ne i (by
      dsimp only [sqv]; rw [h]; norm_num)
    exact quadraticChar_sq_one' hi_ne
  have hχ_mul_sq : ∀ x : ZMod p, x ≠ 0 → ∃ i : Fin m, sqv i = (χ x : ZMod p) * x := by
    intro x hx0
    rcases quadraticChar_dichotomy hx0 with h1 | hm1
    · rw [h1, Int.cast_one, one_mul]
      exact exists_sq_fin_of_isSquare hodd hx0 ((quadraticChar_one_iff_isSquare hx0).mp h1)
    · rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul]
      have hneg_sq : IsSquare (-x) := by
        refine (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx0)).mp ?_
        rw [show -x = (-1) * x by ring, map_mul, hχ_neg1, hm1]
        norm_num
      exact exists_sq_fin_of_isSquare hodd (neg_ne_zero.mpr hx0) hneg_sq
  have hmordell : C = ((∏ j : Fin m, χ ((j.val + 1 : ℕ) : ZMod p) : ℤ) : ZMod p) := by
    have hj_ne : ∀ j : Fin m, ((j.val + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro j h0
      have hdvd := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    let πfun : Fin m → Fin m := fun j => Classical.choose (hχ_mul_sq _ (hj_ne j))
    have hπ : ∀ j : Fin m, sqv (πfun j) = (χ ((j.val + 1 : ℕ) : ZMod p) : ZMod p) *
        ((j.val + 1 : ℕ) : ZMod p) := fun j => Classical.choose_spec (hχ_mul_sq _ (hj_ne j))
    have hπ_inj : Function.Injective πfun := by
      intro j₁ j₂ heq
      have hsq_eq := congrArg sqv heq
      rw [hπ j₁, hπ j₂] at hsq_eq
      rcases quadraticChar_dichotomy (hj_ne j₁) with h1 | h1 <;>
        rcases quadraticChar_dichotomy (hj_ne j₂) with h2 | h2
      · rw [h1, h2, Int.cast_one, one_mul, one_mul] at hsq_eq
        have hval := congrArg ZMod.val hsq_eq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        exact Fin.ext (by omega)
      · rw [h1, h2, Int.cast_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul] at hsq_eq
        have hsum : (((j₁.val + 1) + (j₂.val + 1) : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_add]; linear_combination hsq_eq
        have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp hsum
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      · rw [h1, h2, Int.cast_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul] at hsq_eq
        have hsum : (((j₁.val + 1) + (j₂.val + 1) : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_add]; linear_combination -hsq_eq
        have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp hsum
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      · rw [h1, h2, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul] at hsq_eq
        have hval := congrArg ZMod.val (neg_inj.mp hsq_eq)
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective πfun (Finite.injective_iff_bijective.mp hπ_inj)
    have hprod_eq : ∏ j : Fin m, sqv (π j) =
        ∏ j : Fin m, ((χ ((j.val + 1 : ℕ) : ZMod p) : ZMod p) * ((j.val + 1 : ℕ) : ZMod p)) :=
      Finset.prod_congr rfl fun j _ => hπ j
    rw [Equiv.prod_comp π sqv, Finset.prod_mul_distrib] at hprod_eq
    have hlhs : ∏ j : Fin m, sqv j = C ^ 2 := by
      dsimp only [sqv, C]
      rw [Finset.prod_pow, Fin.prod_univ_eq_prod_range (fun k => ((k + 1 : ℕ) : ZMod p)) m,
        prod_range_succ_eq_factorial m]
    have hrhs2 : ∏ j : Fin m, ((j.val + 1 : ℕ) : ZMod p) = C := by
      dsimp only [C]
      rw [Fin.prod_univ_eq_prod_range (fun k => ((k + 1 : ℕ) : ZMod p)) m,
        prod_range_succ_eq_factorial m]
    rw [hlhs, hrhs2, sq] at hprod_eq
    have hcancel := mul_right_cancel₀ hC_ne hprod_eq
    simpa [Int.cast_prod] using hcancel
  have hCj_ne : ∀ j : Fin m, C * ((j.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro j
    refine mul_ne_zero hC_ne ?_
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  let ε : Fin m → ℤ := fun j => χ (C * ((j.val + 1 : ℕ) : ZMod p))
  have hε_dich : ∀ j : Fin m, ε j = 1 ∨ ε j = -1 := fun j =>
    quadraticChar_dichotomy (hCj_ne j)
  let σfun : Fin m → Fin m := fun j => Classical.choose (hχ_mul_sq _ (hCj_ne j))
  have hσ : ∀ j : Fin m, sqv (σfun j) = (ε j : ZMod p) * (C * ((j.val + 1 : ℕ) : ZMod p)) :=
    fun j => Classical.choose_spec (hχ_mul_sq _ (hCj_ne j))
  have hσ_inj : Function.Injective σfun := by
    intro j₁ j₂ heq
    have hsq_eq := congrArg sqv heq
    rw [hσ j₁, hσ j₂] at hsq_eq
    have hmul : ((ε j₁ : ZMod p) * ((j₁.val + 1 : ℕ) : ZMod p)) * C =
        ((ε j₂ : ZMod p) * ((j₂.val + 1 : ℕ) : ZMod p)) * C := by
      linear_combination hsq_eq
    have hcancel := mul_right_cancel₀ hC_ne hmul
    rcases hε_dich j₁ with h1 | h1 <;> rcases hε_dich j₂ with h2 | h2
    · rw [h1, h2, Int.cast_one, one_mul, one_mul] at hcancel
      have hval := congrArg ZMod.val hcancel
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    · rw [h1, h2, Int.cast_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul] at hcancel
      have hsum : (((j₁.val + 1) + (j₂.val + 1) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add]; linear_combination hcancel
      have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp hsum
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · rw [h1, h2, Int.cast_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul] at hcancel
      have hsum : (((j₁.val + 1) + (j₂.val + 1) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add]; linear_combination -hcancel
      have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp hsum
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · rw [h1, h2, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul] at hcancel
      have hval := congrArg ZMod.val (neg_inj.mp hcancel)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  have hprod_ε : ∏ j : Fin m, ε j = 1 := by
    set s : ℤ := ∏ j : Fin m, χ ((j.val + 1 : ℕ) : ZMod p)
    have hs_dich : s = 1 ∨ s = -1 := by
      have hs_sq : s ^ 2 = 1 := by
        dsimp only [s]
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun j _ => ?_
        have hj_ne : ((j.val + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h0
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        exact quadraticChar_sq_one hj_ne
      exact sq_eq_one_iff.mp hs_sq
    have hχC : χ C = s := by
      rw [hmordell]
      rcases hs_dich with h1 | hm1
      · rw [h1, Int.cast_one, map_one]
      · rw [hm1, Int.cast_neg, Int.cast_one, hχ_neg1]
    have hprod_expand : ∏ j : Fin m, ε j = (χ C) ^ m * s := by
      simp only [ε, map_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, s]
    rw [hprod_expand, hχC, ← pow_succ]
    have hm1_even : Even (m + 1) := hm_odd.add_one
    rcases hs_dich with h1 | hm1
    · rw [h1, one_pow]
    · rw [hm1, hm1_even.neg_one_pow]
  let S₀ : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => (χ (sqv i - sqv j) : ℚ)
  let S₁ : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => (χ (sqv i + sqv j) : ℚ)
  have hS₀_skew : S₀ᵀ = -S₀ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, S₀]
    rw [show sqv j - sqv i = (-1) * (sqv i - sqv j) by ring, map_mul, hχ_neg1]
    push_cast
    ring
  have hS₁_symm : S₁ᵀ = S₁ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, S₁, add_comm]
  have hcomm : S₀ * S₁ = S₁ * S₀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, S₀, S₁]
    have hex : ∀ k : Fin m, ∃ l : Fin m, sqv l = sqv i * sqv j * (sqv k)⁻¹ := by
      intro k
      have hne : sqv i * sqv j * (sqv k)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hsqv_ne i) (hsqv_ne j)) (inv_ne_zero (hsqv_ne k))
      have hsq : IsSquare (sqv i * sqv j * (sqv k)⁻¹) := by
        refine ⟨((i.val + 1 : ℕ) : ZMod p) * ((j.val + 1 : ℕ) : ZMod p) *
          (((k.val + 1 : ℕ) : ZMod p))⁻¹, ?_⟩
        dsimp only [sqv]
        field_simp
      exact exists_sq_fin_of_isSquare hodd hne hsq
    let τfun : Fin m → Fin m := fun k => Classical.choose (hex k)
    have hτ : ∀ k : Fin m, sqv (τfun k) = sqv i * sqv j * (sqv k)⁻¹ :=
      fun k => Classical.choose_spec (hex k)
    have hτ_inv : Function.LeftInverse τfun τfun := by
      intro k
      apply sq_fin_inj
      change sqv (τfun (τfun k)) = sqv k
      rw [hτ (τfun k), hτ k]
      have h1 := hsqv_ne i
      have h2 := hsqv_ne j
      have h3 := hsqv_ne k
      field_simp
    let τ : Equiv.Perm (Fin m) := ⟨τfun, τfun, hτ_inv, hτ_inv⟩
    rw [← Equiv.sum_comp τ (fun k => (χ (sqv i + sqv k) : ℚ) * (χ (sqv k - sqv j) : ℚ))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have halg : (sqv i + sqv (τ k)) * (sqv (τ k) - sqv j) =
        (sqv i * sqv j * ((sqv k)⁻¹) ^ 2) * ((sqv i - sqv k) * (sqv k + sqv j)) := by
      change (sqv i + sqv (τfun k)) * (sqv (τfun k) - sqv j) = _
      rw [hτ k]
      have h3 := hsqv_ne k
      field_simp
    have hχ_eq : χ (sqv i + sqv (τ k)) * χ (sqv (τ k) - sqv j) =
        χ (sqv i - sqv k) * χ (sqv k + sqv j) := by
      rw [← map_mul, halg, map_mul, map_mul, map_mul, map_mul, hχ_sqv i, hχ_sqv j,
        quadraticChar_sq_one' (inv_ne_zero (hsqv_ne k)), one_mul, one_mul, one_mul]
    exact_mod_cast hχ_eq.symm
  let U : Finset (Fin m) := Finset.univ.filter (fun k => ε (σ.symm k) = 1)
  have hU_odd : Odd U.card := by
    let V : Finset (Fin m) := Finset.univ.filter (fun k => ε (σ.symm k) = -1)
    have hdisj : Disjoint U V := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; omega
    have hunion : U ∪ V = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, U, V]
      exact hε_dich (σ.symm k)
    have hcard_sum : U.card + V.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hprod_UV : ∏ k : Fin m, ε (σ.symm k) = (-1 : ℤ) ^ V.card := by
      rw [← hunion, Finset.prod_union hdisj]
      have hU1 : ∏ k ∈ U, ε (σ.symm k) = 1 :=
        Finset.prod_eq_one fun k hk => (Finset.mem_filter.mp hk).2
      have hVm1 : ∏ k ∈ V, ε (σ.symm k) = (-1 : ℤ) ^ V.card := by
        rw [Finset.prod_congr rfl fun k hk => (Finset.mem_filter.mp hk).2, Finset.prod_const]
      rw [hU1, hVm1, one_mul]
    rw [Equiv.prod_comp σ.symm ε, hprod_ε] at hprod_UV
    have hV_even : Even V.card := by
      by_contra hV_not_even
      rw [Nat.not_even_iff_odd] at hV_not_even
      rw [hV_not_even.neg_one_pow] at hprod_UV
      omega
    rcases hm_odd with ⟨a, ha⟩
    rcases hV_even with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  let Mq : Matrix (Fin m) (Fin m) ℚ := (legendreMatrix p).map (Int.castRingHom ℚ)
  have hsubmat : Mq.submatrix id σ.symm =
      Matrix.of fun i k : Fin m => if k ∈ U then S₀ i k else S₁ i k := by
    ext i k
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Mq, Matrix.map_apply,
      Int.coe_castRingHom]
    have hleg : legendreMatrix p i (σ.symm k) =
        χ (sqv i - C * (((σ.symm k).val + 1 : ℕ) : ZMod p)) := by
      change jacobiSym (((i.val + 1 : ℤ) * (i.val + 1 : ℤ)) -
          (m.factorial : ℤ) * ((σ.symm k).val + 1 : ℤ)) p =
        χ (sqv i - C * (((σ.symm k).val + 1 : ℕ) : ZMod p))
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
      congr 1
      dsimp only [sqv, C]
      push_cast
      ring
    have hσk : sqv k = (ε (σ.symm k) : ZMod p) * (C * (((σ.symm k).val + 1 : ℕ) : ZMod p)) := by
      have hσ_app : σfun (σ.symm k) = k := σ.apply_symm_apply k
      simpa only [hσ_app] using hσ (σ.symm k)
    rw [hleg]
    by_cases hkU : k ∈ U
    · have hε1 : ε (σ.symm k) = 1 := (Finset.mem_filter.mp hkU).2
      rw [hε1, Int.cast_one, one_mul] at hσk
      simp [hkU, S₀, hσk]
    · have hεm1 : ε (σ.symm k) = -1 :=
        (hε_dich (σ.symm k)).resolve_left (fun h => hkU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [hεm1, Int.cast_neg, Int.cast_one, neg_one_mul] at hσk
      have hplus : sqv i - C * (((σ.symm k).val + 1 : ℕ) : ZMod p) = sqv i + sqv k := by
        linear_combination -hσk
      simp only [hkU, ↓reduceIte, S₁, Matrix.of_apply]
      rw [hplus]
  have hMq_det0 : Mq.det = 0 := by
    have hperm := congrArg Matrix.det hsubmat
    rw [Matrix.det_permute', det_skew_symm_split_eq_zero S₀ S₁ hS₀_skew hS₁_symm hcomm U hU_odd]
      at hperm
    have hsign_ne : ((Equiv.Perm.sign σ.symm : ℤ) : ℚ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h | h <;> simp [h]
    exact (mul_eq_zero.mp hperm).resolve_left hsign_ne
  have hmap := (Int.castRingHom ℚ).map_det (legendreMatrix p)
  change ((legendreMatrix p).det : ℚ) = Mq.det at hmap
  rw [hMq_det0] at hmap
  exact_mod_cast hmap

/--
Conjecture: $a(n) = 0$ if and only if $p_n \equiv 3 \pmod 4$.
- _Zhi-Wei Sun_, Aug 13 2013

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
theorem conjecture (n : ℕ) (hn : 2 ≤ n) :
    a n = 0 ↔ Nat.nth Nat.Prime (n - 1) % 4 = 3 := by
  set p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have : Fact p.Prime := ⟨hp⟩
  have hgt2 : 2 < p := by
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n - 1 by omega)
    simpa [p, Nat.nth_prime_zero_eq_two] using hmono
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  unfold a
  constructor
  · intro ha0
    by_contra hne3
    have hp1 : p % 4 = 1 := by omega
    exact det_legendreMatrix_ne_zero_of_mod_four_eq_one hp1 ha0
  · intro hp3
    exact det_legendreMatrix_eq_zero_of_mod_four_eq_three hp3

end OeisA226163
