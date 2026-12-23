import Mathlib
import Target

open scoped BigOperators
open Finset

theorem rocchelliProduct_squarefree (n : ℕ) : Squarefree (rocchelliProduct n) := by
  classical
  have he : rocchelliProduct n = ∏ i ∈ range n, Nat.nth Nat.Prime i := by
    unfold rocchelliProduct
    have hr : (List.range n).toFinset=range n := by ext i; simp
    rw [←hr,List.prod_toFinset _ List.nodup_range]
  rw [he]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj hij
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hq := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
    apply Nat.coprime_iff_isRelPrime.mp
    exact (Nat.coprime_primes hp hq).mpr (fun eq => hij (Nat.nth_injective Nat.infinite_setOfPred_prime eq))
  · intro i hi
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).squarefree

theorem rocchelli_same_difference {N r d e : ℕ}
    (hd : 0<d) (he : 0<e)
    (h1 : (r+d)*d=N) (h2 : (r+e)*e=N) : d=e := by
  have ht {a b : ℕ} (ha : 0<a) (hab : a<b) : (r+a)*a < (r+b)*b := by
    calc
      _ < (r+b)*a := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hab _) ha
      _ ≤ _ := Nat.mul_le_mul_left _ hab.le
  rcases lt_trichotomy d e with h|h|h
  · have hg := ht hd h
    omega
  · exact h
  · have hg := ht he h
    omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  classical
  have hs (d : ℕ) (h : rocchelliDivisor n d) : Squarefree d :=
    Squarefree.squarefree_of_dvd h.2.1 (rocchelliProduct_squarefree n)
  refine ⟨hs,?_⟩
  let D : Set ℕ := {d | 0 < d ∧ d < rocchelliPrime n ∧ Squarefree d ∧
    ∃ r, Nat.Prime r ∧ (r+d)*d=rocchelliProduct n}
  let f (d : ℕ) : ℕ := rocchelliProduct n / d-d
  have hD {d : ℕ} (hd : d∈D) :
      Nat.Prime (f d) ∧ (f d+d)*d=rocchelliProduct n ∧ f d+d=rocchelliProduct n/d := by
    obtain ⟨hpos,hlt,hsf,r,hp,he⟩ := hd
    have hq := Nat.div_eq_of_eq_mul_left hpos he.symm
    have hf : f d=r := by unfold f; omega
    exact ⟨hf.symm ▸ hp,hf.symm ▸ he,by omega⟩
  have hf : Set.BijOn f D (rocchelliPrimes n) := by
    refine ⟨?_,?_,?_⟩
    · intro d hd
      obtain ⟨hp,he,hdiv⟩ := hD hd
      exact ⟨hp,d,⟨hd.1,⟨f d+d,by simpa only [mul_comm] using he.symm⟩,hd.2.1⟩,hdiv⟩
    · intro d hd e he hh
      exact rocchelli_same_difference hd.1 he.1 (hD hd).2.1 (hh.symm ▸ (hD he).2.1)
    · intro r hr
      obtain ⟨hp,d,hd,hdiv⟩ := hr
      have he : (r+d)*d=rocchelliProduct n := by
        rw [hdiv,Nat.div_mul_cancel hd.2.1]
      exact ⟨d,⟨hd.1,hd.2.2,hs d hd,r,hp,he⟩,by unfold f; omega⟩
  exact hf.ncard_eq.symm
