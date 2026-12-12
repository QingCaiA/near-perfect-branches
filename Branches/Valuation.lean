import Near

namespace Branches
open Near

theorem cancelOdd {k x y : Nat} (hx : ¬ 2 ∣ x) (h : 2^k ∣ x*y) : 2^k ∣ y := by
  have hc : Nat.Coprime 2 x := by
    have d := Nat.gcd_dvd_left 2 x
    have e := Nat.gcd_dvd_right 2 x
    have p := Nat.gcd_pos_of_pos_left x (by decide : 0 < 2)
    have b := Nat.le_of_dvd (by decide : 0 < 2) d
    have ne : Nat.gcd 2 x ≠ 2 := fun eq => hx (eq ▸ e)
    unfold Nat.Coprime
    omega
  exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.gcd_pow_left_of_gcd_eq_one hc) h

theorem powCompare {i j : Nat} (h : 2^i ≤ 2^j) : i ≤ j := by
  by_cases e : i ≤ j
  · exact e
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ i by omega)
  rw [Nat.pow_succ] at v
  have := Nat.two_pow_pos j
  omega

theorem powDvd {i j : Nat} (h : 2^i ≤ 2^j) : 2^i ∣ 2^j :=
  Nat.pow_dvd_pow _ (powCompare h)

private theorem oddSquare {p : Nat} (ho : ¬ 2 ∣ p) : p^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with h|h <;> rw [h] <;> decide

private theorem doubleSum (p k : Nat) :
    geom p (2*k+1) = (p+1)*geom (p^2) k := by
  induction k with
  | zero => simp [geomSucc,Nat.add_comm]
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,geomSucc,geomSucc,ih,geomSucc,
        ← Nat.pow_mul,show 2*(k+1)=2*k+1+1 by omega,Nat.pow_succ _ (2*k+1+1)]
    grind

theorem parity {p : Nat} (hp : ¬ 2 ∣ p) (e : Nat) :
    geom p e % 2 = (e+1)%2 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [geomSucc,Nat.add_mod,ih,Nat.pow_mod p,show p%2=1 by omega,Nat.one_pow]
    omega

theorem splitEven {p e : Nat} (hp : ¬ 2 ∣ p) (h : 2 ∣ geom p e) :
    ∃ j, geom p e = (p+1)*geom (p^2) j := by
  have := parity hp e
  refine ⟨e/2, ?_⟩
  exact (congrArg (geom p) (show e = 2*(e/2)+1 by omega)).trans (doubleSum _ _)

private theorem consume {p q b c A R T : Nat} (pp : Prime p) (pq : Prime q)
    (hp : ¬2 ∣ p) (hpR : R ≤ 2*p) (hR : 4096 ≤ R)
    (eq : A * (geom p b * geom q c) = 2^T * (R+1) * (p^b*q^c)) :
    ∃ v, ¬ 2 ∣ v ∧ geom p b ∣ (2*(p+1))*v := by
  by_cases h : 2 ∣ geom p b
  · obtain ⟨j,hj⟩ := splitEven hp h
    have hs := oddSquare hp
    by_cases h2 : 2 ∣ geom (p^2) j
    · obtain ⟨k,hk⟩ := splitEven (by omega : ¬ 2 ∣ p^2) h2
      have h4 := oddSquare (by omega : ¬ 2 ∣ p^2)
      have h3 : ¬ 2 ∣ geom ((p^2)^2) k := by
        intro d
        obtain ⟨l,hl⟩ := splitEven (by omega : ¬ 2 ∣ (p^2)^2) d
        let u := (p^2+1)/2
        let w := ((p^2)^2+1)/2
        have hu : 2*u = p^2+1 := by unfold u; omega
        have hw : 2*w = (p^2)^2+1 := by unfold w; omega
        have leak : ∀ z, 2*z = p^2+1 ∨ 2*z = (p^2)^2+1 →
            z ∣ geom p b → q ∣ z := by
          intro z hz hd
          have hzo : ¬ 2 ∣ z := by omega
          have hzR : R+1 < z := by
            have e1 := Nat.mul_le_mul_left p (show 6 ≤ p by omega)
            have e2 := Nat.le_pow (a := p^2) (by decide : 0 < 2)
            rw [← Nat.pow_two] at e1
            omega
          have zp : ¬ p ∣ z := by
            intro dv
            have h0 := Nat.dvd_mul_left_of_dvd dv 2
            have hz1 : p ∣ 1 := by
              rcases hz with hh|hh
              · rw [hh] at h0
                exact (Nat.dvd_add_iff_right (head_dvd (by decide : 0 < 2))).mpr h0
              · rw [hh,← Nat.pow_mul] at h0
                exact (Nat.dvd_add_iff_right (head_dvd (by decide : 0 < 2*2))).mpr h0
            have := Nat.dvd_one.mp hz1
            omega
          by_cases hq : q ∣ z
          · exact hq
          have all : z ∣ 2^T * (R+1) * (p^b*q^c) := by
            rw [← eq]
            exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hd _) _
          have co : Nat.Coprime z (2^T * (p^b*q^c)) := by
            have cp : ∀ {r j : Nat}, Prime r → ¬ r ∣ z → Nat.Coprime z (r^j) := by
              intro r j hr hn
              apply Nat.gcd_pow_right_of_gcd_eq_one
              have pos := Nat.gcd_pos_of_pos_left r (show 0 < z by omega)
              by_cases e : 2 ≤ z.gcd r
              · obtain ⟨s,hsp,hsd⟩ := prime_factor e
                have es := hsp.eq_of_dvd hr (Nat.dvd_trans hsd (Nat.gcd_dvd_right _ _))
                exact False.elim (hn (es ▸ Nat.dvd_trans hsd (Nat.gcd_dvd_left _ _)))
              omega
            exact (cp primeTwo hzo).mul_right ((cp pp zp).mul_right (cp pq hq))
          rw [Nat.mul_right_comm] at all
          have := Nat.le_of_dvd (show 0 < R+1 by omega) (co.dvd_of_dvd_mul_left all)
          omega
        have du : q ∣ u := leak u (.inl hu) (by
          rw [hj,hk,← hu]
          exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) _)
        have dw : q ∣ w := leak w (.inr hw) (by
          rw [hj,hk,hl,← hw]
          exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd
            (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) _) _)
        have d1 : q ∣ p^2+1 := hu ▸ Nat.dvd_mul_left_of_dvd du 2
        have d2 : q ∣ (p^2)^2+1 := hw ▸ Nat.dvd_mul_left_of_dvd dw 2
        have e : (p^2)^2+1 = (p^2+1)*(p^2-1)+2 := by
          have hl2 := Nat.le_pow (a := p) (by decide : 0 < 2)
          obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p^2 by omega)
          rw [hv,Nat.add_sub_cancel_left]
          grind
        rw [e] at d2
        have d4 := (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd d1 (p^2-1))).mpr d2
        have qq := pq.1
        have qq2 := Nat.le_of_dvd (by decide : 0 < 2) d4
        have : q = 2 := by omega
        rw [this] at du
        unfold u at du
        omega
      refine ⟨((p^2+1)/2)*geom ((p^2)^2) k,?_,?_⟩
      · exact fun d => (primeTwo.2 _ _ d).elim (by omega) h3
      conv => lhs; rw [hj,hk,show p^2+1=2*((p^2+1)/2) by omega]
      exact ⟨1,by rw [Nat.mul_one]; ac_rfl⟩
    exact ⟨geom (p^2) j,h2,by rw [hj, Nat.mul_assoc]; exact Nat.dvd_mul_left _ _⟩
  exact ⟨geom p b,h,Nat.dvd_mul_left _ _⟩

theorem twoPart_control {p q b c A R s : Nat} (pp : Prime p) (pq : Prime q)
    (hp : ¬2 ∣ p) (hq : ¬2 ∣ q) (hpR : R ≤ 2*p) (hqR : R ≤ 2*q) (hR : 4096 ≤ R)
    (hA : ¬2 ∣ A)
    (eq : A * (geom p b * geom q c) = 2^s * (R+1) * (p^b*q^c)) :
    2^s ∣ 4*(p+1)*(q+1) := by
  obtain ⟨v,hv,dv⟩ := consume pp pq hp hpR hR eq
  obtain ⟨u,hu,du⟩ := consume (A := A) (T := s) (b := c) (c := b) pq pp hq hqR hR (by
    rw [Nat.mul_comm (geom q c),Nat.mul_comm (q^c)]; exact eq)
  have d : 2^s ∣ geom p b * geom q c := cancelOdd hA (by
    rw [eq]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _)
  have dd := Nat.dvd_trans d (Nat.mul_dvd_mul dv du)
  rw [show 2*(p+1)*v*(2*(q+1)*u) = v*u*(4*(p+1)*(q+1)) by grind] at dd
  exact cancelOdd (fun h => (primeTwo.2 _ _ h).elim hv hu) dd

end Branches
