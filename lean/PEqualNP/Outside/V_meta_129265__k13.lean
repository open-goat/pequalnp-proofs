import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129265__k13
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else match hs with | h::hs'=>if ab0 c (p++q) a b z u v h then some hs' else none | []=>none
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 hs
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    cases hs' with | nil=>cases br | cons hi _=>dsimp only at br;cases ok:ab0 C pq a b z u v hi;rw [ok] at br;cases br;exact ad0 ht hn nk ok
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end
def w0:=0xf0f0f0f0f0f0f0f0
def w1:=0xaaaaaaaaaaaaaaaa
def w2:=0xffff0000ffff0000
def w3:=0xff00ff00ff00ff00
def w4:=0xcccccccccccccccc
def w5:=0xffffffff00000000
def w6:=0xffaaffaaffaaffaa
def w7:=0xffccffccffccffcc
def w8:=0xffcc0000ffcc0000
def w9:=0xfff0fff0fff0fff0
def w10:=0xfafafafafafafafa
def w11:=0xfcfcfcfcfcfcfcfc
def w12:=0x3333000033330000
def w13:=0xffffccccffffcccc
def w14:=0xffffff00ffffff00
def w15:=0xff000000ff000000
def w16:=0x5555000055550000
def w17:=0xfafa0000fafa0000
def w18:=0xf0f00000f0f00000
def w19:=0x5050505050505050
def w20:=0xf000f000f000f0
def w21:=0xf0f00000f0f0000
def w22:=0xaa00aa00aa00aa
def w23:=0xf000f000f000f000
def w24:=0xffaa0000ffaa0000
def w25:=0xcc00cc00cc00cc
def w26:=0xaaaa0000aaaa0000
def w27:=0xa0a0a0a0a0a0a0a
def w28:=0xf0c0f0c0f0c0f0c
def w29:=0x33000000330000
def w30:=0xc0c0c0c0c0c0c0c
def w31:=0xf0a0f0a0f0a0f0a
def w32:=0xfffcf0f0fffcf0f0
def w33:=0xff000000ff0000
def w34:=0xff00cc00ff00cc
def w35:=0xfc00fc00fc00fc00
def w36:=0xf000f000f000f00
def w37:=0x4444444444444444
def w38:=0xaa88aa88aa88aa88
def w39:=0xf0a0f0a0f0a0f0a0
def w40:=0xfffff0f0fffff0f0
def w41:=0xfa00fa00fa00fa
def w42:=0x3300330033003300
def w43:=0x3330333033303330
def w44:=0x5577000055770000
def w45:=0xfafaf0f0fafaf0f0
def w46:=0xffeeaaaaffeeaaaa
def w47:=0xcccc0000cccc
def w48:=0xff000000ff00
def w49:=0xfc00fc00fc00fc
def w50:=0xa0a0a0a0a0a0a0a0
def w51:=0xcc00cc00cc00cc00
def w52:=0xeeeeeeeeeeeeeeee
def w53:=0xf0f30000f0f30000
def w54:=0xff33ff00ff33ff00
def w55:=0x30f0f00030f0f0
def w56:=0x2222222222222222
def w57:=0xafaf0000afaf0000
def w58:=0xfafaaaaafafaaaaa
def w59:=0x505000005050000
def w60:=0xfcfcf0f0fcfcf0f0
def w61:=0x22002200220022
def w62:=0x3333330033333300
def w63:=0xcc00ff00cc00ff00
def w64:=0xf0c0f0c0f0c0f0c0
def w65:=0xffffffccffffffcc
def w66:=0x5454545454545454
def w67:=0x5544000055440000
def w68:=0x5544554455445544
def w69:=0xc0c0c0c0c0c0c0c0
def w70:=0xcc88cc88cc88cc88
def w71:=0xf3f3f0f0f3f3f0f0
def w72:=0xfaf8faf8faf8faf8
def w73:=0xfcf0fcf0fcf0fcf0
def w74:=0xffee0000ffee0000
def w75:=0xfffcfffcfffcfffc
def w76:=0xf0000000f0000
def w77:=0xf0c00000f0c0000
def w78:=0x5550555055505550
def w79:=0xcccc0000cccc0000
def w80:=0xccff0000ccff0000
def w81:=0xcfcccfcccfcccfcc
def w82:=0xf5f50000f5f50000
def w83:=0xfaaafaaafaaafaaa
def w84:=0xfcfc0000fcfc0000
def w85:=0xff00f000ff00f000
def w86:=0xff0aff0aff0aff0a
def w87:=0xff44ff44ff44ff44
def w88:=0xffccccccffcccccc
def w89:=0xfffcccccfffccccc
def w90:=0xffff00000000
def w91:=0xfff00000fff0000
def w92:=0xaa00aa00aa00aa00
def w93:=0xaaa0aaa0aaa0aaa0
def w94:=0xaf8caf8caf8caf8c
def w95:=0xafaeafaeafaeafae
def w96:=0xdcdcdcdcdcdcdcdc
def w97:=0xf0f50000f0f50000
def w98:=0xf0faf0faf0faf0fa
def w99:=0xf0ff0000f0ff0000
def w100:=0xf0fff0f0f0fff0f0
def w101:=0xfac8fac8fac8fac8
def w102:=0xffa0ffa0ffa0ffa0
def w103:=0xffdc5050ffdc5050
def w104:=0xffeeffeeffeeffee
def w105:=0xfff00000fff00000
def w106:=0xfffafffafffafffa
def w107:=0x22aaaa0022aaaa
def w108:=0xf3f00000f3f0000
def w109:=0x5050f0f05050f0f0
def w110:=0x5073000050730000
def w111:=0x5554505055545050
def w112:=0xaa880000aa880000
def w113:=0xaafaaafaaafaaafa
def w114:=0xbbbbaaaabbbbaaaa
def w115:=0xcccfcccccccfcccc
def w116:=0xf0c00000f0c00000
def w117:=0xf0f0f000f0f0f000
def w118:=0xf5f5f0f0f5f5f0f0
def w119:=0xfaea0000faea0000
def w120:=0xfaeafaeafaeafaea
def w121:=0xfaf8f0f0faf8f0f0
def w122:=0xff0f0000ff0f0000
def w123:=0xffff00ccffff00cc
def w124:=0xffff3330ffff3330
def w125:=0x333000003330
def w126:=0xfff00000fff0
def w127:=0xa222a000a222a
def w128:=0xaaaaa000aaaaa
def w129:=0x50f0f00050f0f0
def w130:=0xfc00f000fc00f0
def w131:=0x300030003000300
def w132:=0xa0aaaaa0a0aaaaa
def w133:=0xf0a00000f0a0000
def w134:=0xf0affaa0f0affaa
def w135:=0xf0cffcc0f0cffcc
def w136:=0x3030303030303030
def w137:=0xa0a0f0f0a0a0f0f0
def w138:=0xaaaa2222aaaa2222
def w139:=0xafae0000afae0000
def w140:=0xc0c0f0f0c0c0f0f0
def w141:=0xccffccccccffcccc
def w142:=0xf000f0f0f000f0f0
def w143:=0xf0a2f0a2f0a2f0a2
def w144:=0xf0f0fcfcf0f0fcfc
def w145:=0xf0f3f0f0f0f3f0f0
def w146:=0xf2f2f2f2f2f2f2f2
def w147:=0xf300f300f300f300
def w148:=0xf3f0f3f0f3f0f3f0
def w149:=0xfaeaaaaafaeaaaaa
def w150:=0xfc00f000fc00f000
def w151:=0xffaa0000ffaaffaa
def w152:=0xffdd0000ffdd0000
def w153:=0xfff0ccc0fff0ccc0
def w154:=0xfffaf0f0fffaf0f0
def w155:=0xffffaaaaffffaaaa
def w156:=0x30003000300030
def w157:=0x32fafa0032fafa
def w158:=0x50005000500050
def w159:=0x55000000550000
def w160:=0xcf00cc00cf00cc
def w161:=0xee00ee00ee00ee
def w162:=0xfa000000fa0000
def w163:=0xff00f000ff00f0
def w164:=0x202020202020202
def w165:=0x2aa02aa02aa02aa
def w166:=0x300ff000300ff00
def w167:=0x303000003030000
def w168:=0x504050405040504
def w169:=0x537000005370000
def w170:=0xaaa0aaa0aaa0aaa
def w171:=0xe0e0e0e0e0e0e0e
def w172:=0xf030f000f030f00
def w173:=0xf0e0f0e0f0e0f0e
def w174:=0x2222000022220000
def w175:=0x3300000033000000
def w176:=0x3322332233223322
def w177:=0x3333333033333330
def w178:=0x33ff000033ff0000
def w179:=0x5050000050500000
def w180:=0x5151505051515050
def w181:=0x5500550055005500
def w182:=0x5a5a5a5a5a5a5a5a
def w183:=0x5f5f00005f5f0000
def w184:=0x8888888888888888
def w185:=0x8888aaaa8888aaaa
def w186:=0xa8a8a8a8a8a8a8a8
def w187:=0xaa88ffccaa88ffcc
def w188:=0xaaa8aaa8aaa8aaa8
def w189:=0xaaaa2220aaaa2220
def w190:=0xaaaaaaa0aaaaaaa0
def w191:=0xaabafafaaabafafa
def w192:=0xaf8c0000af8c0000
def w193:=0xafaaafaaafaaafaa
def w194:=0xafaeaaaaafaeaaaa
def w195:=0xafafaaaaafafaaaa
def w196:=0xbbaabbaabbaabbaa
def w197:=0xcc88ffaacc88ffaa
def w198:=0xccccffccccccffcc
def w199:=0xcceecceecceeccee
def w200:=0xcececececececece
def w201:=0xdcdcccccdcdccccc
def w202:=0xdcdcfcfcdcdcfcfc
def w203:=0xf0a00000f0a00000
def w204:=0xf0a2ffaaf0a2ffaa
def w205:=0xf0c0ffccf0c0ffcc
def w206:=0xf0f0a0a0f0f0a0a0
def w207:=0xf0f0f0f000000000
def w208:=0xf0f20000f0f20000
def w209:=0xf0f2f0f2f0f2f0f2
def w210:=0xf0fa0000f0fa0000
def w211:=0xf2f2f0f0f2f2f0f0
def w212:=0xf5f4f0f0f5f4f0f0
def w213:=0xfa00fafafa00fafa
def w214:=0xfaaaf0a0faaaf0a0
def w215:=0xfaf0faf0faf0faf0
def w216:=0xfaf80000faf80000
def w217:=0xfaf8aa88faf8aa88
def w218:=0xfafb0000fafb0000
def w219:=0xfcfff0f0fcfff0f0
def w220:=0xfefefefefefefefe
def w221:=0xff0fff00ff0fff00
def w222:=0xff22ff22ff22ff22
def w223:=0xff330000ff330000
def w224:=0xff33cc00ff33cc00
def w225:=0xff444444ff444444
def w226:=0xff50ff50ff50ff50
def w227:=0xff54ff54ff54ff54
def w228:=0xff88ffaaff88ffaa
def w229:=0xffaaaaaaffaaaaaa
def w230:=0xffaaff00ffaaff00
def w231:=0xfff0f0f0fff0f0f0
def w232:=0xfffa0000fffa0000
def w233:=0xfffff000fffff000
def w234:=0xfffffff0fffffff0
def w235:=0xf0f00000f0f0
def w236:=0xfcf00000fcf0
def w237:=0xffcc0000ffcc
def w238:=0xa000a000a000a
def w239:=0x10f0f00010f0f0
def w240:=0x73005000730050
def w241:=0xaaffaa00aaffaa
def w242:=0xcc0ccc00cc0ccc
def w243:=0xcccccc00cccccc
def w244:=0xdc00dc00dc00dc
def w245:=0xf0000000f00000
def w246:=0xf0f0f000f0f0f0
def w247:=0xf300f000f300f0
def w248:=0xfc00cc00fc00cc
def w249:=0xfcfcfc00fcfcfc
def w250:=0xfff0f000fff0f0
def w251:=0x3aa03aa03aa03aa
def w252:=0xa0a00000a0a0000
def w253:=0xa0a0aaa0a0a0aaa
def w254:=0xc00ff000c00ff00
def w255:=0xcae0cae0cae0cae
def w256:=0xcff0c0c0cff0c0c
def w257:=0xf0000000f000000
def w258:=0xf0500000f050000
def w259:=0xf050f000f050f00
def w260:=0xf0a0f000f0a0f00
def w261:=0xf0e0a0a0f0e0a0a
def w262:=0xf0effee0f0effee
def w263:=0xf5af0f00f5af0f0
def w264:=0xffc0ffc0ffc0ffc
def w265:=0x1111000011110000
def w266:=0x2233222222332222
def w267:=0x2323000023230000
def w268:=0x2323222223232222
def w269:=0x3030000030300000
def w270:=0x3033303030333030
def w271:=0x3232323232323232
def w272:=0x3300ff003300ff00
def w273:=0x3330fff03330fff0
def w274:=0x3333303033333030
def w275:=0x33ff30f033ff30f0
def w276:=0x4f444f444f444f44
def w277:=0x5022502250225022
def w278:=0x5055505050555050
def w279:=0x5070f0f05070f0f0
def w280:=0x5073505050735050
def w281:=0x5505000055050000
def w282:=0x5544aaaa5544aaaa
def w283:=0x5566aaaa5566aaaa
def w284:=0x7272505072725050
def w285:=0x7373505073735050
def w286:=0x88aa88aa88aa88aa
def w287:=0x8a8aaaaa8a8aaaaa
def w288:=0xa0aaa0aaa0aaa0aa
def w289:=0xa0f0a0f0a0f0a0f0
def w290:=0xa2a0a2a0a2a0a2a0
def w291:=0xa2a2a2a2a2a2a2a2
def w292:=0xaaffaaaaaaffaaaa
def w293:=0xaf23af00af23af00
def w294:=0xaf8caa88af8caa88
def w295:=0xb0b0b0b0b0b0b0b0
def w296:=0xbabaaaaababaaaaa
def w297:=0xc4c4c4c4c4c4c4c4
def w298:=0xc8c8fafac8c8fafa
def w299:=0xcc00c000cc00c000
def w300:=0xcc00cccccc00cccc
def w301:=0xcc00cf00cc00cf00
def w302:=0xcc44ff44cc44ff44
def w303:=0xccaaffaaccaaffaa
def w304:=0xcccfcc00cccfcc00
def w305:=0xccdcccdcccdcccdc
def w306:=0xccfeccfeccfeccfe
def w307:=0xcfcc0f00cfcc0f00
def w308:=0xd0d0f0f0d0d0f0f0
def w309:=0xdcdc0000dcdc0000
def w310:=0xdddc0000dddc0000
def w311:=0xdddcdddcdddcdddc
def w312:=0xe0e0e0e0e0e0e0e0
def w313:=0xeaeaeaeaeaeaeaea
def w314:=0xeaeafafaeaeafafa
def w315:=0xeeaaffaaeeaaffaa
def w316:=0xeecceecceecceecc
def w317:=0xf030f000f030f000
def w318:=0xf030f030f030f030
def w319:=0xf050f050f050f050
def w320:=0xf0a20000f0a2f0a2
def w321:=0xf0c0f0f0f0c0f0f0
def w322:=0xf0e00000f0e00000
def w323:=0xf0f00000f0f0f0f0
def w324:=0xf0f000f0f0f000f0
def w325:=0xf0f10000f0f10000
def w326:=0xf0f20022f0f20022
def w327:=0xf0f2fafaf0f2fafa
def w328:=0xf0f5f0f0f0f5f0f0
def w329:=0xf0fa00aaf0fa00aa
def w330:=0xf0fcf0fcf0fcf0fc
def w331:=0xf1f1f0f0f1f1f0f0
def w332:=0xf300f000f300f000
def w333:=0xf3f30000f3f30000
def w334:=0xf8f8fafaf8f8fafa
def w335:=0xfa0afaaafa0afaaa
def w336:=0xfaaafafafaaafafa
def w337:=0xfabafaaafabafaaa
def w338:=0xfaf80000faf8faf8
def w339:=0xfbfbfafafbfbfafa
def w340:=0xfc00fcfcfc00fcfc
def w341:=0xfc00ff00fc00ff00
def w342:=0xfca8fca8fca8fca8
def w343:=0xfcccfcfcfcccfcfc
def w344:=0xfcdcfcdcfcdcfcdc
def w345:=0xfcf00000fcf00000
def w346:=0xfeaafeaafeaafeaa
def w347:=0xff003300ff003300
def w348:=0xff00cc00ff00cc00
def w349:=0xff00ccccff00cccc
def w350:=0xff050000ff050000
def w351:=0xff0a0000ff0a0000
def w352:=0xff0c0c0cff0c0c0c
def w353:=0xff230000ff230000
def w354:=0xff33f030ff33f030
def w355:=0xff550000ff550000
def w356:=0xff55ff00ff55ff00
def w357:=0xff88cc88ff88cc88
def w358:=0xffaf0000ffaf0000
def w359:=0xffce0a0affce0a0a
def w360:=0xffcf0000ffcf0000
def w361:=0xffdc0000ffdc0000
def w362:=0xffdcffdcffdcffdc
def w363:=0xffeca0a0ffeca0a0
def w364:=0xffee0022ffee0022
def w365:=0xfff0ff00fff0ff00
def w366:=0xfffa5050fffa5050
def w367:=0xfffaaaaafffaaaaa
def w368:=0xfffaff00fffaff00
def w369:=0xfffc0000fffc0000
def w370:=0xfffc0030fffc0030
def w371:=0xfffc00ccfffc00cc
def w372:=0xfffefafafffefafa
def w373:=0xffff00f0ffff00f0
def w374:=0xffff0f0cffff0f0c
def w375:=0xffff3300ffff3300

def s0_T : Nat := 3182967604875373612
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32]
def s0_QM : List Nat := [1,2,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w4,w312],[w96,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w56,w4,w0],[w19,w4,w0],[w50,w4,w0],[w4,w52,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [1]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w1,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x1203]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w1,w295],[w313,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w136,w1,w0],[w37,w1,w0],[w1,w69,w0],[w1,w52,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w1,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [531]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2:=[[w1,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 7668058320836127338
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64]
def s3_QM : List Nat := [1,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_1:=[[w1,w69]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2:=[[w30,w1,w4],[w136,w1,w0],[w1,w69],[w1,w69,w4],[w1,w69,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 2 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 5 = s3_d_2.length := rfl
def s3_d_3:=[[w1,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 5) (nx := s3_x_2) (decHints s3_P 5 [0x10243]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2:=[[w1,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w4,w146],[w200,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w27,w4,w0],[w56,w4,w0],[w4,w52,w0],[w4,w0,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [1]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w1,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [786]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 2893606913523066920
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32]
def s6_QM : List Nat := [1,2,4,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1:=[[w27,w56],[w184,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2:=[[w27,w1,w4],[w56,w1,w0],[w184,w1,w0],[w50,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 4 [0x1100]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3:=[[w1,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [786]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 2170205185142300190
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16]
def s7_QM : List Nat := [1,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1:=[[w52,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2:=[[w56,w4,w0],[w37,w1,w0],[w1,w52,w0],[w4,w52,w0],[w52,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3:=[[w1,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [0x10432]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 7957419012188434030
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64]
def s8_QM : List Nat := [1,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1:=[[w291,w4],[w1,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2:=[[w27,w1,w4],[w30,w1,w4],[w50,w1,w4],[w1,w69,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [1]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3:=[[w1,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x1302]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 646276407923050744
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,64,128,2048]
def s9_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 1939392182312639210
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512,2048,4096]
def s10_QM : List Nat := [1,4,16,256,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2]]
def s10_d_5:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 9 [0x3e21e122e1be0]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 191405904785572520
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,128,512]
def s11_QM : List Nat := [1,2,4,16,64,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x8e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 646839366466537722
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,2048]
def s12_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 3241515293398019324
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def s13_QM : List Nat := [1,2,256,512,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12948046500200494
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32]
def s14_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 16918593107414149834
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s15_QM : List Nat := [1,4,16,32,256,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 3380566053639302890
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s16_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4]]
def s16_d_4:=[[w1,w4,w23,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [2]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 1 = s16_d_4.length := rfl
def s16_d_5:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 1) (nx := s16_x_4) (decHints s16_P 8 [0x23249e19e0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 790393795055717112
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,32,64,128,512,2048]
def s17_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x5e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 552262331160725418
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,128,256,512,1024]
def s18_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 9852337469565601978
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,128,2048,32768]
def s19_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 254457261656114056
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,128,256,512]
def s20_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x5e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 264027556895392682
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,128,256,512]
def s21_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 192531821872546476
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[]),(0,[(1,0,1)]),(2,[(0,0,2)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(1,[(2,0,2)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(2,[(2,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,7,9],[0,1,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,128,512]
def s22_QM : List Nat := [1,2,16,64,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4,12,5,13,22,14,19,6,7,15,16,17],[27,18,20,26,28,29,30,8,21,23,25,54,9,24,31,38],[39,55,57,59,10,11,32,33,34,35,36,37,40,41,42,43],[44,45,46,47,48,49,50,51,52,53,56,58]]
def s22_d_2:=[[w165,w11,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := rfl
def s22_d_3:=[[w22,w27,w30,w3],[w22,w27,w4,w9],[w22,w1,w11,w9],[w49,w131,w1,w0],[w49,w42,w1,w0],[w49,w1,w11,w9],[w165,w0,w11,w3],[w28,w1,w11,w3],[w78,w11,w3,w9],[w290,w4,w0,w3],[w92,w1,w11,w9],[w93,w11,w3,w9],[w188,w4,w0,w3],[w188,w0,w11,w3],[w1,w98,w11,w3],[w1,w146,w11,w3],[w1,w148,w11,w3],[w1,w215,w11,w3],[w1,w35,w11,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 1) (nx := s22_x_2) (decHints s22_P 5 [0x50e450]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 19 = s22_d_3.length := rfl
def s22_d_4:=[[w238,w1,w4,w0,w3],[w61,w1,w4,w0,w3],[w22,w27,w4,w0,w3],[w22,w30,w1,w0,w3],[w22,w36,w1,w4,w0],[w22,w56,w4,w0,w3],[w22,w1,w4,w0,w9],[w22,w1,w0,w11,w3],[w49,w1,w4,w0,w3],[w49,w1,w0,w11,w3],[w164,w1,w4,w0,w3],[w164,w1,w0,w11,w3],[w131,w1,w0,w11,w3],[w27,w30,w1,w3],[w27,w1,w4,w3,w9],[w30,w92,w1,w0,w3],[w28,w1,w4,w0,w3],[w56,w1,w0,w11,w3],[w56,w1,w0,w3,w7],[w42,w1,w0,w11,w3],[w43,w1,w4,w0,w3],[w78,w4,w0,w3,w9],[w286,w1,w4,w0,w3],[w288,w1,w4,w0,w3],[w186,w1,w4,w0,w3],[w186,w1,w0,w11,w3],[w92,w1,w4,w0,w9],[w92,w1,w0,w11,w3],[w38,w1,w4,w0,w3],[w93,w1,w4,w0,w3],[w93,w4,w0,w3],[w93,w4,w0,w3,w9],[w1,w4,w199,w0,w3],[w1,w4,w200,w0,w3],[w1,w4,w81,w0,w3],[w1,w4,w316,w0,w3],[w1,w4,w0,w98,w3],[w1,w4,w0,w146,w3],[w1,w4,w0,w148,w3],[w1,w4,w0,w215,w3],[w1,w4,w0,w3,w86],[w1,w4,w0,w3,w222],[w1,w4,w0,w3,w75],[w1,w4,w11,w3,w9],[w1,w0,w35,w11,w3],[w1,w0,w11,w3,w7],[w1,w0,w11,w3,w75],[w1,w11,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 19) (nx := s22_x_3) (decHints s22_P 109 [0x9408b970cb157506,0x1b45b1b2b4b103b0,0xb1b0b001b0b2b9b,0x9b24005ba06725,0x261c4011c107b63b,0x8b0e2eb266840ab8,0x22cab609b2db05b1,0x4fb0abb016b41314,0x114bbb47b44eb98a,0]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 48 = s22_d_4.length := rfl
def s22_d_5:=[[w22,w1,w4,w0,w3],[w27,w1,w4,w0,w3],[w30,w1,w0,w3],[w36,w1,w4,w0,w3],[w56,w1,w4,w0,w3],[w42,w1,w4,w0,w3],[w92,w1,w4,w0,w3],[w1,w4,w0,w11,w3],[w1,w4,w0,w3,w7],[w1,w4,w0,w3,w9],[w1,w0,w11,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 48) (nx := s22_x_4) (decHints s22_P 247 [0xb0e2059d0175d123,0x6bcbcb2ba0e23924,0x35dd302186d1003b,0x8bfb01b00920020,0xb0fb1e01e10103e1,0x1ec2231e00b2b0b5,0x30e03b30e03137d,0x137ed308ad012110,0x31bb1ab4b22ac112,0x13c1103bd013dc22,0x3cd0138d1231131,0xc9c35b5c230e2622,0x282fc041ab4134,0x6c103c17c10e0101,0xc2721dbb137b0c30,0x119b00c03131e17,0xc2523d4d2d6b4c8b,0xbc10c1008c06c2c,0xb40d0e041e03030e,0xe08c001004a45c4e,0x2cdb00ffd0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 11 = s22_d_5.length := rfl
def s22_d_6:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 11) (nx := s22_x_5) (decHints s22_P 26 [0xa02526b072013b21,0x2b0db04b17b10918]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 4389950722111454444
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(2,0,2),(3,3,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s23_QM : List Nat := [1,2,16,256,512,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s23_d_3:=[[w1,w4,w318,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [6]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
def s23_d_4:=[[w25,w1,w4,w0,w3],[w42,w1,w4,w0,w3],[w1,w51,w4,w0,w3],[w1,w4,w0,w3,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (decHints s23_P 12 [0x24020253102]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 4 = s23_d_4.length := rfl
def s23_d_5:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 4) (nx := s23_x_4) (decHints s23_P 19 [0x1e10e020015e0200,0x3e17398]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 242635132242887518
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[1,0,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[(1,0,2)]),(3,[(1,0,2)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(2,[(2,0,2)]),(2,[(1,0,1)]),(3,[(1,0,1)]),(3,[(2,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,64,256,512]
def s24_QM : List Nat := [1,32,128,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,14,15,16,20,21,22],[17,18,23,24,26,28,29,19,35,36,37,38,25,27,39,40],[41,43,44,46,47,48,49,52,53,10,11,12,13,30,31,32],[33,34,42,45,50,51]]
def s24_d_3:=[[w161,w4,w0,w6],[w41,w4,w0,w6],[w49,w1,w11,w9],[w49,w4,w0,w6],[w49,w0,w11,w6],[w255,w0,w3],[w171,w1,w11,w3],[w31,w1,w11,w3],[w31,w4,w6,w9],[w31,w11,w3,w6],[w28,w1,w11,w3],[w1,w306,w0,w3],[w1,w11,w6,w9],[w95,w4,w0,w3],[w4,w11,w6,w9],[w11,w6,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 11 [0x44553520e455]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 16 = s24_d_3.length := rfl
def s24_d_4:=[[w22,w30,w0,w3],[w22,w4,w0,w11,w3],[w22,w0,w11,w3],[w161,w1,w4,w0,w3],[w41,w1,w4,w0,w3],[w49,w1,w4,w0,w3],[w49,w1,w0,w11,w3],[w30,w1,w0,w3,w6],[w30,w0,w3,w6],[w171,w1,w4,w0,w3],[w31,w1,w4,w0,w3],[w31,w4,w0,w3,w6],[w28,w1,w4,w0,w3],[w271,w1,w4,w0,w3],[w176,w1,w4,w0,w3],[w176,w4,w0,w3,w6],[w43,w1,w4,w0,w3],[w66,w1,w4,w0,w3],[w66,w1,w0,w11,w3],[w68,w1,w4,w0,w3],[w78,w1,w4,w0,w3],[w1,w4,w0,w220,w3],[w1,w4,w0,w3,w104],[w1,w4,w0,w3,w106],[w1,w4,w0,w3,w75],[w1,w4,w0,w6,w9],[w1,w4,w11,w3,w9],[w1,w52,w0,w11,w3],[w1,w0,w11,w220,w3],[w1,w0,w11,w3,w6],[w1,w0,w11,w3,w7],[w1,w0,w11,w3,w75],[w1,w11,w3,w9],[w4,w52,w0,w3,w6],[w4,w0,w10,w3,w6],[w4,w0,w11,w3,w6],[w4,w0,w3,w6,w104],[w4,w0,w3,w6,w106],[w4,w0,w6,w9],[w0,w11,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 16) (nx := s24_x_3) (decHints s24_P 137 [0x862e494950e8cb98,0x25b20b11c0a00779,0x188661e56581b6b1,0x102c4b7b033b32b1,0x9b042112530038b,0xb0e42b402b2411ab,0xbb79b78b238b3b29,0x21a3522111b74477,0xb6a55b3ab0e520b,0x334b65566bb6ab,0x446b77b0e6bb7655]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 40 = s24_d_4.length := rfl
def s24_d_5:=[[w22,w4,w0,w3],[w30,w1,w0,w3],[w1,w4,w52,w0,w3],[w1,w4,w0,w10,w3],[w1,w4,w0,w11,w3],[w1,w4,w0,w3,w6],[w1,w4,w0,w3,w7],[w1,w4,w0,w3,w9],[w1,w0,w11,w3],[w4,w0,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 40) (nx := s24_x_4) (decHints s24_P 216 [0x5e3eca91b0b939e0,0x84b3b81e21e125e1,0xcfc01010e01e21da,0x27bdb20d115c0e09,0x20ac2020e035beb3,0x136bfb3002c1db12,0xbbc3d0db042145c,0x24c11717c12122e1,0x60ac0509c03cb0c3,0x1eb1533b6c3032e0,0x33008b2fb233cab,0xc23131e17c5d0eb,0xfb033cc33c119b2,0x22d10c1228c24c6d,0x4d47d4243e23230e,0x8c220e171b4dc6c4,0xb5dcbc572b8d70e2,0xc33bb59d5351e364,0xe01c6ad60e3c]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 10 = s24_d_5.length := rfl
def s24_d_6:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 10) (nx := s24_x_5) (decHints s24_P 28 [0x7bcb0205b0101b0,0x312b120b14b6b13a,0x323b2]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 787016043794795244
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,512,2048]
def s25_QM : List Nat := [1,2,16,256,1024,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s25_d_3:=[[w93,w4,w0,w3],[w1,w81,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 2 = s25_d_3.length := rfl
def s25_d_4:=[[w36,w1,w4,w0,w3],[w1,w4,w0,w3,w9],[w1,w0,w3,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 2) (nx := s25_x_3) (decHints s25_P 8 [0x11330415]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 3 = s25_d_4.length := rfl
def s25_d_5:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 3) (nx := s25_x_4) (decHints s25_P 11 [0x42520e163e1be0]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 3238137542137097456
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,1),(0,3,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,32,64,128,1024,2048,8192]
def s26_QM : List Nat := [1,2,4,8,256,512,4096,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s26_d_3:=[[w1,w4,w0,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [6]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
def s26_d_4:=[[w30,w1,w4,w0,w3],[w136,w1,w4,w0,w3],[w1,w69,w4,w0,w3],[w1,w4,w0,w11,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 12 [0x132040220502]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 4 = s26_d_4.length := rfl
def s26_d_5:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 4) (nx := s26_x_4) (decHints s26_P 15 [0x1739812e025e0200,126]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 9262356915991249034
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,128,32768]
def s27_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3:=[[w1,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 646542154729585322
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (3689348814741910323,6,[2,0,3,4],false) := mkSlice (w := 0) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (71777214294589695,4,[0,2,4,1],false) := mkSlice (w := 0) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (14355442858917939,3,[2,0,4],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(3689348814741910323,6,[2,0,3,4],false),(12297829382473034410,4,[4,3,2,1],true),(71777214294589695,4,[0,2,4,1],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(1229782938247303441,4,[2,3,4],false),(3472328296227680304,4,[0,3,4],false),(4919131752989213764,4,[2,3,4],false),(13889313184910721216,4,[0,3,4],false),(14355442858917939,3,[2,0,4],false),(14699973487531969536,3,[0,2,4],false),(12297641735351828480,3,[1,2,3],false),(14757170082422194176,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_13
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(2,[]),(3,[]),(4,[]),(0,[]),(1,[]),(9,[]),(5,[]),(6,[]),(12,[]),(10,[]),(8,[]),(11,[]),(6,[(0,0,1)]),(7,[(1,0,2)]),(6,[(2,0,1)]),(7,[(1,0,1)]),(9,[(1,0,1)]),(9,[(1,0,2)]),(0,[(0,2,3)]),(1,[(3,2,3)]),(6,[(0,0,2)]),(7,[(2,0,1)]),(1,[(1,2,3),(0,0,4)]),(6,[(0,0,2),(0,0,1)]),(13,[]),(1,[(1,1,3)]),(1,[(1,2,3)]),(8,[(0,0,1)]),(8,[(0,0,2)]),(9,[(2,0,1)]),(9,[(2,0,2)]),(8,[(0,0,2),(0,0,1)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,19,20,21,22,23,27],[0,2,4,6,8,10,16,17,18,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728]
def s28_QM : List Nat := [1,4,16,64,256,1024,65536,131072,262144,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 33 33 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,3,6,4,8,9,7,10,13,33,41,14,37,12],[11,15,16,34,35,38,42,43,17,18,36,39,40,44,5,19],[20,21,22,23,24,45,46,47,48,51,52,54,55,57,25,26],[27,28,29,30,31,32,49,50,53,56,58,59,60,61,62,63],[64,65,66,67,68]]
def s28_d_3:=[[w91,w4,w18,w83],[w4,w18,w335,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [173]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 2 = s28_d_3.length := rfl
def s28_d_4:=[[w20,w137,w1,w4,w2],[w253,w4,w117,w3,w2],[w132,w4,w23,w18,w2],[w170,w4,w23,w18,w2],[w91,w1,w4,w23,w18],[w91,w4,w0,w83,w2],[w1,w4,w23,w18,w233],[w1,w4,w23,w206,w2],[w1,w4,w23,w117,w2],[w1,w4,w23,w122,w2],[w4,w23,w18,w83,w2],[w4,w23,w18,w58,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 2) (nx := s28_x_3) (decHints s28_P 11 [0xbdb40b0b48d9d8b,0xebeb]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 12 = s28_d_4.length := rfl
def s28_d_5:=[[w48,w20,w1,w4,w0,w2],[w20,w181,w1,w4,w0,w2],[w20,w16,w1,w4,w0,w2],[w20,w1,w113,w4,w0,w2],[w20,w1,w4,w23,w2],[w20,w1,w4,w0,w15,w2],[w20,w1,w4,w0,w122,w2],[w20,w1,w4,w0,w2,w373],[w20,w1,w4,w0,w2,w155],[w246,w1,w4,w0,w3,w2],[w33,w1,w4,w23,w0,w2],[w132,w4,w18,w0,w3,w2],[w170,w4,w23,w0,w2],[w91,w1,w4,w23,w0,w2],[w91,w1,w4,w0,w3,w2],[w16,w1,w4,w23,w0,w2],[w137,w1,w4,w0,w3,w2],[w289,w1,w4,w0,w3,w2],[w1,w4,w23,w18,w3,w2],[w1,w4,w23,w18,w2],[w1,w4,w23,w0,w83,w2],[w1,w4,w23,w0,w6,w2],[w1,w4,w23,w0,w2,w155],[w1,w4,w23,w0,w2,w233],[w1,w4,w23,w0,w2,w14],[w1,w4,w142,w0,w3,w2],[w1,w4,w39,w0,w3,w2],[w1,w4,w324,w0,w3,w2],[w1,w4,w206,w0,w3,w2],[w1,w4,w117,w0,w3,w2],[w1,w4,w117,w3,w2],[w1,w4,w0,w3,w122,w2],[w4,w23,w0,w83,w2],[w4,w18,w0,w58,w3,w2],[w4,w0,w83,w3,w2],[w4,w0,w58,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 12) (nx := s28_x_4) (decHints s28_P 209 [0x30e03400b0040404,0x403bb4000e240bb,0x65b17329005402b4,0x6d997c0e2aa99b7d,0x3bab03407cfb6b2,0x334720050b050405,0x49c9c9b2cfbcb40,0x9003b0c31b441e04,0x1c402b40640adb,0x300501b4001b0c24,0x611c051200530051,0xb8b0e731b08c4b05,0x30bb503831b888c4,0xa27b2db9db997b22,0x2c6eb2beb7bcbab2,0x7211777b2771197b,0x112b2b77112b2b]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 36 = s28_d_5.length := rfl
def s28_d_6:=[[w235,w1,w4,w0,w3,w2],[w48,w1,w4,w0,w3,w2],[w20,w1,w4,w0,w3,w2],[w20,w1,w4,w0,w2],[w33,w1,w4,w0,w3,w2],[w19,w1,w4,w0,w3,w2],[w181,w1,w4,w0,w3,w2],[w16,w1,w4,w0,w3,w2],[w1,w4,w23,w0,w3,w2],[w1,w4,w23,w0,w2],[w1,w4,w18,w0,w3,w2],[w1,w4,w0,w15,w3,w2],[w1,w4,w0,w3,w6,w2],[w1,w4,w0,w3,w2,w155],[w1,w4,w0,w3,w2,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 36) (nx := s28_x_5) (decHints s28_P 479 [0x332081e050406118,0x800442e08740e02,0x20022552061120e,0x28893d7730e210f0,0xe05030611380e20b,0x36b4050f3830e021,0xab0e03b2044e08b3,0x1e04006b3fb330b3,0x2e041e00c31c303b,0x31e048e09b6b1b6b,0x2233fd0030350611,0xcb4b5c5c4b734b5c,0x11e05010e082323,0x43e011071812131,0x10011551011070,0x665b22e1718121cd,0x11551011728b27,0xb82e1612131bd001,0x80f212409bdc7665,0x8e052002a0d21626,0x3b20e0cc2820e024,0x2041e0cb22d20ec0,0xa1da1e02aca60fdd,0xed203b04be0400dc,0xf70f1642e0fc0bc2,0x4006c6c70162c690,0xc0e0233208446e05,0x716124c9081e0fce,0xbb024c9205094c2,0x160e1228230e2ab2,0x65150101065b1e12,0x17371301000f30d7,0xb1e18160e14d6118,0x1b1d515010108865,0x167718311201020f,0x53503030885d4b13,0x20303040f330f32d,0x220e328]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 15 = s28_d_6.length := rfl
def s28_d_7:=[[w1,w4,w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 15) (nx := s28_x_6) (decHints s28_P 47 [0x6ac6ab00600e53c0,0x3c05001c6bc60c,0xb0bb1b55053c0505,0x8bcc2c00b0cb0fb9,59]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 254731057231363212
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,7,[3,1,2,4],false) := mkSlice (w := 0) s29_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (281470681808895,4,[1,3,2,0],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_13 : SliceProp true s29_R s29_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_14 : SliceProp true s29_R s29_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_15 : SliceProp true s29_R s29_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_16 : SliceProp true s29_R s29_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_17 : SliceProp true s29_R s29_T (93823560602965,3,[3,1,2],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,7,[3,1,2,4],false),(12297829382473034410,6,[1,2,3,4],false),(1085102592571150095,6,[0,3,1,4],false),(18446462603027742720,5,[0,1,2,3],false),(14757395258967641292,4,[4,3,2,0],true),(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[1,3,2,0],false),(1229782938247303441,4,[3,2,4],false),(6124988953138320640,4,[1,2,4],false),(2459565876494606882,4,[3,2,4],false),(361700864190383365,4,[3,1,4],false),(723401728380766730,4,[1,3,4],false),(12249977906276641280,4,[1,2,4],false),(12297641735351828480,4,[1,2,3],false),(1085086035472220160,4,[0,3,1],false),(11574427654092267680,3,[1,3,4],false),(13889313184910721216,3,[0,3,4],false),(93823560602965,3,[3,1,2],false)]
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_17
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(8,[]),(3,[]),(4,[]),(5,[]),(2,[]),(6,[]),(1,[]),(0,[]),(14,[]),(13,[]),(9,[]),(11,[]),(10,[]),(15,[]),(12,[]),(16,[]),(17,[]),(8,[(1,0,1)]),(2,[(0,1,2)]),(7,[(2,0,2)]),(7,[(0,0,2)]),(2,[(1,1,2)]),(7,[(0,0,1)]),(2,[(2,1,2)]),(0,[(1,1,2),(0,4,0)]),(7,[(1,1,2)]),(8,[(2,0,1)]),(0,[(1,2,3),(0,0,4)]),(0,[(0,0,3)]),(0,[(2,0,1)]),(0,[(3,1,3)]),(2,[(3,1,2)]),(7,[(2,0,1)]),(9,[(0,0,2)]),(0,[(3,1,3),(3,4,0)]),(0,[(1,1,2)]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(2,0,3)]),(11,[(0,1,2)]),(0,[(1,1,3),(0,0,4)]),(0,[(2,0,2)]),(9,[(0,0,1)]),(0,[(0,0,3),(1,1,4)]),(0,[(1,2,3),(0,0,3)]),(0,[(3,2,3)]),(7,[(3,1,2)]),(8,[(1,1,2)]),(8,[(2,1,2)]),(8,[(3,0,1)]),(9,[(2,0,2)]),(14,[(1,0,1)]),(0,[(0,0,3),(1,2,4)]),(0,[(1,2,3),(1,1,2)]),(0,[(2,0,3),(1,4,1)]),(0,[(2,0,3),(2,0,1)]),(0,[(3,2,0),(1,4,1)]),(2,[(1,2,1),(0,4,3)]),(0,[(1,0,3)]),(0,[(2,1,2)]),(0,[(2,1,3)]),(7,[(3,0,1)]),(8,[(0,1,2)]),(8,[(3,1,2)]),(12,[(1,0,1)]),(14,[(2,0,1)]),(14,[(3,0,2)]),(0,[(0,0,3),(1,1,2)]),(0,[(0,0,3),(2,1,2)]),(0,[(1,1,2),(0,4,3)]),(0,[(1,1,2),(2,4,0)]),(0,[(1,1,2),(3,4,0)]),(0,[(1,2,3),(2,0,2)]),(0,[(1,2,3),(3,1,4)]),(0,[(2,1,2),(2,0,2)]),(0,[(2,1,3),(0,0,3)]),(0,[(3,1,0),(1,4,2)]),(0,[(3,1,0),(1,4,3)]),(0,[(3,1,3),(1,4,2)]),(9,[(0,0,2),(0,0,1)]),(14,[(1,0,1),(0,2,3)]),(14,[(3,0,2),(1,3,1)]),(0,[(1,1,2),(0,0,3),(2,4,5)]),(0,[(1,1,2),(1,2,3),(0,4,0)]),(0,[(1,2,3),(0,0,3),(1,1,2)]),(0,[(1,2,3),(0,0,4),(2,1,5)]),(0,[(1,2,3),(3,1,4),(3,5,0)]),(0,[(2,1,2),(0,0,3),(1,4,5)]),(0,[(3,1,3),(1,4,2),(0,5,0)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,7,11,13,14,15,19,23,25],[1,5,6,9,17,18,21,27,29,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,128,2048,8192,16384,32768,524288,8388608,33554432]
def s29_QM : List Nat := [2,32,64,512,131072,262144,2097152,134217728,536870912,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 90 90 1023 10 10 1024 (ofL [1127000493261825,1074791425]) (ofL [1152921504606846975,1099511627775]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,4,10,6,9,5,7,14,12,11,16,17,13],[18,15,8,20,19,21,28,23,22,25,97,103,27,91,92,95],[96,101,108,136,24,26,90,93,94,102,116,29,30,31,34,35],[98,99,100,104,109,114,123,32,33,36,37,39,40,41,105,106],[107,112,113,117,120,122,124,126,129,132,141,144,147,156,168,42],[44,45,55,110,111,115,119,121,125,128,131,133,134,139,140,143],[146,150,151,153,154,155,158,159,160,162,163,164,165,166,167,170],[172,173,177,178,38,43,46,47,48,49,50,51,52,53,54,56],[57,58,118,127,130,135,137,138,142,145,148,149,152,157,161,169],[171,174,175,176,182,183,184,186,188,59,60,61,62,63,64,65],[66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81],[82,83,84,85,86,87,88,89,179,180,181,185,187,189]]
def s29_d_4:=[[w48,w1,w4,w219,w3],[w130,w1,w4,w60,w15],[w166,w1,w4,w3,w40],[w251,w4,w0,w3,w2],[w1,w4,w150,w60,w15],[w1,w4,w35,w15,w40],[w63,w4,w0,w87,w2],[w302,w4,w0,w3,w2],[w70,w81,w0,w3,w2],[w70,w0,w3,w88,w2],[w303,w4,w0,w3,w2],[w4,w0,w35,w87,w2],[w4,w0,w35,w227,w2],[w4,w0,w3,w357,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 8 [0x146f37f3b4b13b3b]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 14 = s29_d_4.length := rfl
def s29_d_5:=[[w236,w1,w4,w73,w3,w2],[w48,w178,w1,w4,w0,w3],[w48,w1,w4,w80,w0,w3],[w48,w1,w4,w73,w3,w2],[w48,w1,w4,w60,w3],[w241,w4,w0,w15,w3,w2],[w25,w1,w4,w0,w85,w2],[w25,w1,w11,w3,w2,w40],[w242,w1,w4,w0,w85,w2],[w130,w1,w4,w60,w3,w2],[w249,w1,w4,w0,w3,w2],[w33,w1,w4,w0,w147,w2],[w33,w1,w4,w0,w35,w2],[w163,w1,w4,w11,w2],[w250,w1,w4,w0,w15,w3],[w166,w1,w4,w0,w3,w2],[w254,w1,w4,w0,w3,w2],[w256,w1,w4,w0,w3,w2],[w36,w1,w4,w15,w3,w40],[w36,w70,w4,w0,w3,w2],[w28,w1,w4,w53,w3,w2],[w28,w1,w4,w3,w2,w374],[w21,w37,w4,w0,w15,w3],[w21,w70,w4,w0,w3,w2],[w21,w4,w0,w15,w3,w6],[w21,w4,w0,w3,w87,w2],[w175,w4,w0,w3,w6,w2],[w42,w4,w0,w15,w6,w2],[w273,w1,w4,w0,w3,w2],[w12,w197,w4,w0,w3,w2],[w12,w4,w0,w3,w87,w2],[w275,w1,w4,w0,w3,w2],[w37,w63,w4,w0,w3,w2],[w37,w4,w80,w0,w3,w2],[w37,w4,w0,w99,w3,w2],[w37,w4,w0,w35,w3,w2],[w37,w4,w0,w84,w3,w2],[w276,w4,w0,w3,w2],[w66,w4,w0,w35,w3,w2],[w66,w4,w0,w84,w3,w2],[w1,w299,w4,w0,w85,w2],[w1,w51,w4,w0,w85,w2],[w1,w51,w198,w0,w3,w2],[w1,w51,w81,w0,w3,w2],[w1,w51,w0,w3,w88,w2],[w1,w301,w4,w0,w3,w2],[w1,w63,w4,w0,w3,w2],[w1,w4,w307,w0,w3,w2],[w1,w4,w0,w332,w3,w2],[w1,w4,w0,w147,w15,w2],[w1,w4,w0,w150,w3,w2],[w1,w4,w0,w35,w15,w2],[w1,w4,w0,w340,w3,w2],[w1,w4,w0,w341,w3,w2],[w1,w4,w0,w60,w15,w3],[w1,w4,w0,w15,w349,w3],[w1,w4,w0,w3,w352,w2],[w1,w4,w0,w3,w223,w40],[w1,w4,w0,w3,w354,w2],[w1,w4,w150,w60,w3,w2],[w1,w4,w35,w73,w3,w2],[w1,w4,w35,w3,w2,w40],[w1,w4,w345,w73,w3,w2],[w1,w4,w73,w15,w3,w2],[w1,w4,w84,w3,w40],[w1,w4,w60,w15,w3],[w1,w4,w11,w15,w3,w40],[w1,w4,w219,w3,w2],[w193,w4,w0,w99,w3,w2],[w196,w4,w80,w0,w3,w2],[w114,w63,w4,w0,w3,w2],[w63,w4,w315,w0,w3,w2],[w63,w4,w0,w3,w6,w2],[w70,w4,w0,w15,w3,w2],[w70,w0,w11,w3,w2],[w197,w4,w0,w3,w2],[w4,w80,w0,w3,w6,w2],[w4,w81,w0,w3,w6,w2],[w4,w0,w99,w3,w6,w2],[w4,w0,w35,w346,w3,w2],[w4,w0,w35,w3,w6,w2],[w4,w0,w342,w3,w2],[w4,w0,w84,w3,w6,w2],[w4,w0,w11,w3,w87,w2],[w4,w0,w11,w3,w227,w2],[w4,w0,w15,w3,w225,w2],[w4,w0,w3,w225,w2],[w4,w0,w3,w229,w88,w2],[w4,w0,w3,w6,w88,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 14) (nx := s29_x_4) (decHints s29_P 403 [0x8b02b01bbc3b3b04,0xb8b3b8b3b6600770,0x8b8b3b04f3b04f8,0xbacac4b0d3f5bb15,0x1671b0097f5bb5b1,0xba5b4467f902c16f,0xaa5b2ba5b75b42b5,0x7e3f115477a41141,0x73b1c13b093c3b09,0xf1a26fa05d04b6b1,0x7f156f11047f11e3,0x1b51044f0ab07d55,0xc0fbac1090fb15c1,0xa0036c04b10ba5,0xa0b0ba0ba0b00a0b,0x740bb54003ec100b,0xbf3f2b71f2740bb5,0x3b090a7f092b3b45,0xb03cb091e0c7f090,0xb1753b0915b24c3c,0x1b209ac11b1b7f3,0x2bcb01bdc07cba3f,0xb5b4c68a3f77f4b0,0xb6aa2ba02b01b401,0xe3b0e463c6443ba4,0x63b3d60603d3bab0,0xc63d3b87f762cdc6,0xa63ba44aa2ba5b64,0x3b03b010ba1bc644,0xb0b0e0506d100c0e,0xe5110ba0ba0e04,0xb15d0ba0e51b0e05,0xbcc00bcb01b0b104,0xba0e1b5b001b1bc,0x4b16c0b00a0e00ba,0xb0e05001ec0b01b1,0x3b56b55006b10f5a,0x100c6d101]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 89 = s29_d_5.length := rfl
def s29_d_6:=[[w47,w1,w4,w0,w15,w3],[w48,w42,w1,w4,w0,w3,w2],[w48,w1,w51,w4,w0,w3,w2],[w48,w1,w79,w4,w0,w3],[w237,w1,w4,w0,w3],[w25,w21,w1,w4,w0,w3,w2],[w25,w1,w4,w0,w3,w2,w40],[w25,w1,w0,w11,w3,w2],[w243,w1,w4,w0,w15,w3,w2],[w49,w1,w4,w0,w11,w3,w2],[w33,w30,w1,w4,w0,w3,w2],[w33,w1,w4,w0,w11,w3,w2],[w163,w1,w4,w0,w2],[w131,w1,w4,w0,w3,w2],[w167,w1,w4,w0,w3,w2],[w30,w36,w1,w4,w3,w2],[w30,w1,w4,w0,w15,w3,w2],[w30,w1,w0,w3,w7,w2],[w257,w1,w4,w0,w3,w2],[w36,w37,w4,w0,w3,w2],[w36,w1,w51,w4,w0,w3,w2],[w36,w1,w79,w4,w0,w3,w2],[w36,w1,w4,w0,w99,w3,w2],[w36,w1,w4,w0,w15,w3,w2],[w36,w1,w4,w3,w2,w40],[w36,w193,w4,w0,w3,w2],[w36,w4,w0,w3,w6,w2],[w28,w1,w4,w0,w3,w2],[w28,w1,w4,w3,w2],[w21,w37,w4,w0,w3,w2],[w21,w1,w51,w4,w0,w3,w2],[w21,w1,w4,w0,w15,w3],[w21,w4,w0,w3,w6,w2],[w175,w1,w4,w0,w3,w2],[w42,w37,w4,w0,w3,w2],[w42,w1,w4,w80,w0,w3,w2],[w42,w1,w4,w0,w15,w3,w2],[w42,w1,w4,w0,w3,w2,w375],[w42,w196,w4,w0,w3,w2],[w42,w4,w0,w3,w6,w2],[w272,w1,w4,w0,w3,w2],[w43,w1,w4,w0,w3,w2],[w12,w37,w4,w0,w3,w2],[w12,w1,w63,w4,w0,w3,w2],[w12,w1,w4,w0,w3,w54,w2],[w12,w114,w4,w0,w3,w2],[w12,w4,w0,w3,w6,w2],[w274,w1,w4,w0,w3,w2],[w62,w1,w4,w0,w3,w2],[w178,w1,w4,w0,w3,w2],[w37,w4,w0,w11,w3,w2],[w37,w4,w0,w15,w3,w2],[w66,w4,w0,w11,w3,w2],[w1,w51,w4,w0,w15,w3,w2],[w1,w51,w4,w0,w3,w2,w40],[w1,w63,w4,w0,w3,w2],[w1,w79,w4,w0,w15,w3],[w1,w79,w4,w0,w3,w9,w2],[w1,w4,w198,w0,w3,w2],[w1,w4,w80,w0,w3,w2],[w1,w4,w141,w0,w3,w2],[w1,w4,w81,w0,w3,w2],[w1,w4,w0,w330,w3,w2],[w1,w4,w0,w99,w3,w2],[w1,w4,w0,w100,w3,w2],[w1,w4,w0,w147,w3,w2],[w1,w4,w0,w148,w3,w2],[w1,w4,w0,w333,w3,w2],[w1,w4,w0,w71,w3,w2],[w1,w4,w0,w35,w11,w3,w2],[w1,w4,w0,w35,w3,w2],[w1,w4,w0,w73,w3,w2],[w1,w4,w0,w84,w11,w3,w2],[w1,w4,w0,w84,w3,w2],[w1,w4,w0,w60,w3,w2],[w1,w4,w0,w11,w15,w3,w2],[w1,w4,w0,w15,w3,w88,w2],[w1,w4,w0,w15,w3,w231,w2],[w1,w4,w0,w15,w3,w40],[w1,w4,w0,w347,w3,w2],[w1,w4,w0,w348,w3,w2],[w1,w4,w0,w85,w3,w2],[w1,w4,w0,w85,w2],[w1,w4,w0,w3,w223,w2],[w1,w4,w0,w3,w8],[w1,w4,w0,w3,w8,w2],[w1,w4,w0,w3,w88,w2],[w1,w4,w0,w3,w105,w2],[w1,w4,w0,w3,w231,w2],[w1,w4,w100,w3,w2],[w1,w4,w73,w3,w2],[w1,w4,w60,w3,w2],[w1,w4,w11,w3,w9,w2],[w1,w4,w11,w3,w2,w40],[w1,w0,w11,w3,w7,w2],[w70,w4,w0,w3,w2],[w4,w0,w11,w3,w6,w2],[w4,w0,w15,w3,w229,w2],[w4,w0,w15,w3,w6,w2],[w4,w0,w3,w87,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 89) (nx := s29_x_5) (decHints s29_P 2461 [0xfab511e4f2276225,0x733ab50ab05055f6,0xc2150301b3000e27,0xe0f028c001b144f3,0x2202c27cc8b150,0xb2e58b0e562238b2,0x23e177dc78b228b8,0x5e137377e159e15e,0xbc3f36f6254b4070,0x3ff4f02011f28454,0x4b0015cfb1b0acd,0x1b01b3e0309b082e,0x15b5bcdfb5b5b2e0,0x1b066001b3b2135,0x143a6f6b15b9b083,0x471c6c1840150f03,0xe1ec7515bd4f1318,0xe27740c479e150cf,0x9b340e3003399305,0xe3b6faa40e3a6223,0x3399309c45b45b0,0xe3a6342f11340e30,0x8440b30e14643ba0,0x4433400440474114,0x2bddaa4be6f2b4b8,0x6f2622f16052f01c,0x1c030e0702b01b8,0x82bdb1b2e01b002b,0x99402b2b002b882b,0xba6470e40330e044,0x4f0ba060e43b0ea2,0xb0b110330e00b0b8,0xb110b0b11b0f55a0,0x8001b0ba10b10ba0,0x584dd10b002f03,0x44723bb2f8404b4f,0x410b627822415481,0x48442bbb4b0e47c8,0xaa4b2b4b1411460e,0x42b6b40b4474bc6f,0x42b401148411477c,0xb0bb2f4540b4111b,0x41440b110b10b0b2,0xb10b110a33f00b41,0x19da0b31f55a4b14,0x110110ba2e10b0e,0xe162241000e10330,0x4db1e13432b3e1a1,0xf41e12b3341e14db,0xddbe16b5e181f491,0x5033005501e13dd3,0xa1f4b550b66f11a5,0x470560f0e50b0e5,0x1822766784c3f4b5,0x660f0e3b60e1680e,0x227768683bad64b6,0x1514f11a550a14f0,0xe50b0e570f50b51,0x3399300e5ad54b,0xe33b638c38340e3,0xb3a301101333bfc,0xf00100100bd35300,0x203159c2b3323bc2,0x17f510380f01b620,0x3000b3a3110e0623,0xe1010010301c2f35,0x3f55fc2e00baa0b0,0x180f00101010102,0x1130084485e0901b,0x19130662e01b2e06,0x2230110034011001,0x3fd0311431130e16,0xf1e0a0f1130b3a30,0xb3314dd2f0030090,0x53b8c1316b3b058,0xd2f36b30b3a0e31e,0xb5560303b5030500,0xe155e2f11fc0baa0,0x505050e013f5b1f0,0x402200339930e050,0xe350220a4f11303,0x1191302243d6f5,0xe102200110834311,0x1384485e0221e130,0x2c62e01b3e08c1,0x31e063f4b30e04b,0x11d1f0ba0ba0e033,0x5f75f5011353c0f3,0x5ab3030551150508,0x560f56b10fa0ba0b,0x1b4b01b301550e15,0x1b1e30401b65f1e0,0xf36b3e1f0b40b400,0x782fab01b15353d0,0xac4b5012f623020,0x901f1fc1f020841b,0xf3b4d3b904d0935f,0x2204d4d3be2f3ba0,0xb8b3301103384480,0xab0e3b65662b2b8,0x2f01f6223b3d0606,0x66360e1630e10e6a,0x52674f0108422773,0xf5939030303371f3,0x380e233e0f732271,0x3b01121033008c34,0x3b63b23f6090bd0e,0x886425f468331010,0x1031e13c6330110,0x103438363e193101,0x3354f3f3f300601,0x4f33fdb2b9390303,0x113103302f42e35,0xdb2bdb2b32263008,0xd4116e01947e0100,0xb0f0e3b42261e1c,0x123030763b31f609,0x4811846647716216,0x1010101e1a0e1764,0x411303074471e194,0x2263e1447461e171,0xe01b2e091b3e0114,0x443141001c2e01c2,0xea2ba6c22f622600,0x10103307fa904040,0x226011049c331c2b,0x424e01b1e0963e04,0xa2ba0040f1164432,0x203327fa904047a,0x220411c4f4647332,0x303ebe1feb01beb0,0x1f5beb5b3314cb80,0x90eb0945f909bebd,0xcb9bebebcb43fcb,0x135b5b335b089b3,0x2f45b5b405b1062f,0xe0ecf0f6226339b7,0x5b49b0e02b6e01b9,0x42263119b49b49b4,0x3b332480d0f3b96f,0x763b53f6090c0f0e,0xf6406206020e3030,0xe0763330f1164692,0x47464747ae01b94b,0x6f701f322641132f,0x3621f7840301b517,0x1f73f3b261f0f37d,0x74624fa210636515,0x1e575561f5121286,0x21f6b252261f561f,0xe267c1e768682ab7,0xe0953e01211228d0,0x21007748485e0552,0xf095905520f52212,0x3020f20f0e59020,0x1227748482ab0e3,0xbb0959055bb52210,0x1f30305bbbb2e590,0x2474741412b5c2bf,0x72e5bb551e212212,0x74471e25bb1e5744,0x47471e22b5d2b94f,0x89e0960e011e05e2,0xb4e1003e1611f484,0xb361e132b32bbe16,0xb4e1664f2b61e13a,0xb3630302e1010116,0x101664f2b648483a,0xf83f3351f33b3e10,0x12f2b39390303051,0x13020243383361e3,0x9610116b1e10301,0x242177630300e101,0x4fa47aa2ba5e10e4,0x1e47430307490402,0xb5e1221412124246,0x12b442b9e16b2e16,0x147461e17167761e,0xf4e05bae01bbe03e,0x82f4bc415f45b462,0x1b001bae05bcc5b,0x6474646d405f03fe,0x4b5b2b4b6dc77a2f,0x2b481b45ba41141a,0x40040445b440405b,0x4ba4b34f2b4b7448,0x1b4474b34fa44bb4,0x72f4040fb2b481b4,0x21f400404492f644,0x301b1b480c45b447,0xb00304b305b5b301,0xe35b3db2b0e385b2,0xf6e018e033003381,0x10b0e052e012e003,0x151f2f70f550b9d1,0xb01b5b0b1b0b01b0,0x1b1b0ba001b003f1,0x155f1baa1143f0ba,0xf600a5553f1b111b,0xba6560e53b61b73,0x2e101156656b10f6,0x80f1fc083f015166,0xfa0ba0b53d0e1f2f,0xe100f14c15ad5110,0x1000b063f00e153,0xb190f05010010010,0xe10e0a1f550b7e10,0x4e151]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 100 = s29_d_6.length := rfl
def s29_d_7:=[[w47,w1,w4,w0,w3,w2],[w48,w1,w4,w0,w3,w2],[w25,w1,w4,w0,w3,w2],[w33,w1,w4,w0,w3,w2],[w30,w1,w4,w0,w3,w2],[w36,w1,w4,w0,w3,w2],[w21,w1,w4,w0,w3,w2],[w42,w1,w4,w0,w3,w2],[w12,w1,w4,w0,w3,w2],[w37,w4,w0,w3,w2],[w1,w51,w4,w0,w3,w2],[w1,w79,w4,w0,w3,w2],[w1,w4,w0,w11,w3,w2],[w1,w4,w0,w15,w3,w2],[w1,w4,w0,w3,w7,w2],[w1,w4,w0,w3,w9,w2],[w1,w4,w0,w3,w2,w13],[w1,w4,w0,w3,w2,w40],[w1,w4,w0,w3,w2,w14],[w4,w0,w3,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 100) (nx := s29_x_6) (decHints s29_P 1222 [0xf0e010e080e07be0,0x58e006f0e020045,0x1e2bc2e21e7205fe,0x2027b02122992201,0x280e270e200e2f4f,0x715511500f2e10d2,0x1100f00f51515171,0xc22c113c1e752122,0xe12272e271171e2c,0x5f5e092e07b0e021,0xf0e020e010080e01,0xfb8e019e010e063,0xccd5ccd1e11e016e,0x162f10102e102e14,0x81e1d7f92f1e100e,0xc7de16b4e10d2e18,0x1e17162261e177d6,0x10e08ae023e16226,0x25f0e020e0a2f0e0,0x8ae01bae0f5f0e0,0x830f484884e050f0,0x1f0b017d7740f484,0x2b047b041f19499a,0x40e80e102b0c472f,0x1f1182f60f24277c,0x8816b419d0b110b4,0x880b171141f1fc11,0x91f2b1181f830f44,0x8ad48180e1882b77,0x794970417170f48,0x77c40e2078d47704,0x5b3f4b4b0e877141,0xf54b8448b1f54b4b,0x867224b65b3f4ba0,0x62262b4c2b90f844,0x2c1f6280e2884848,0xd09399e1f1b00672,0xc321f2b830e17b01,0x23284fbd30e082b0,0xf01001d1005fd1f,0x11d0d0f101b01b0b,0x110030301b01b0,0xc2b9c2b119c30301,0xa4f50012c1c0f2b9,0xb830e27b02d09399,0x112fbd3878d3b2f2,0x2d3b1e0e4f02f13,0x8c507050e0f03b0,0x30303030602052d,0x62262b72b7200220,0x8f9090907b906226,0xb032f090909902,0x6b0be0f050b0f06b,0x55f0fb1f550b9d0b,0x1bee07b0e092e06b,0x881e0e7f35fde0,0x13e022f0e020e01d,0xb01f9b81f119b5e0,0x4fe013c142f90f9,0x881e0f7f03fde01b,0xe02d0094f0e010e0,0x22691f711f71e027,0xded4b06cc2252f66,0x8801b4032f04b00e,0xd4f91b00937bed00,0xb0701bed0c5f1b09,0xb5f3088383008001,0x95f480e030303fb0,0x2fc2f488a5f48488,0x3f2fe2f0c316d13d,0xd116c7713f8d3272,0x95017151f0f51150,0x5f11967b0d01918f,0x3f76b616b2110d1d,0x5d85f23f06740f1,0x252f6c0f1142fbd6,0xc68783f33f866bc2,0x6231f2670f711777,0x10110e22e10e2c1f,0x11010106b01000e,0x90e100117b10011,0x100350f0b5f30101,0x82e1303011d0e100,0x2bdb74f180f2e181,0x65f75f3e10e02bdb,0x10ae16b6e1dc21e1,0xe188495f483e100e,0xb7711ff1f100e102,0xf5e14848183e1812,0xfdfd501120e173,0x205fd05507070505,0x929200227b20020,0xd0e2002003030303,0x2e272e282e21e722,0x3f550e010e21243f,0x93f1e58544882e59,0x9200e27b202e2525,0xc2b01f884a5f4892,0x8b4f200e202e22b5,0x1f2283e282ad4848,0xe21253f255f2e23,0x5f8e154e10e2ec21,0xe11e71100e105e1e,0xe1c4f100e1011e21,0x5e121172e1811e21,0xf111b0b1bc5f1b12,0x551b0e911908f9d0,0x550b9119fc110b8c,0x919151d5f97b1a0f,1]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 20 = s29_d_7.length := rfl
def s29_d_8:=[[w1,w4,w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 20) (nx := s29_x_7) (decHints s29_P 45 [0x7b986d97b7b90e7b,0x7b97b97b7b9d97b8,0xcfb3c8d7d8dcec89,0x84c830f85dbc40f6,0xcc2c7c0c5c850f]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 242819077102283434
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,16,24),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (1085102592571150095,6,[0,4,3,1],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (71777214294589695,6,[1,0,4,2],false) := mkSlice (w := 0) s30_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (6148914691236517205,5,[4,2,1,3],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (1229782938247303441,4,[4,3,2],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (361700864190383365,4,[4,3,1],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_15 : SliceProp true s30_R s30_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_16 : SliceProp true s30_R s30_T (71776119077928960,4,[1,0,2],false) := mkSlice (w := 16) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_17 : SliceProp true s30_R s30_T (3674993371882992384,3,[0,4,2],false) := mkSlice (w := 8) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_18 : SliceProp true s30_R s30_T (1080880403494997760,3,[0,4,1],false) := mkSlice (w := 8) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false),(3689348814741910323,6,[0,3,4,2],false),(1085102592571150095,6,[0,4,3,1],false),(71777214294589695,6,[1,0,4,2],false),(6148914691236517205,5,[4,2,1,3],false),(14757395258967641292,5,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(3472328296227680304,4,[0,3,4],false),(1229782938247303441,4,[4,3,2],false),(361700864190383365,4,[4,3,1],false),(13889313184910721216,4,[0,3,4],false),(14355442858917939,4,[0,2,4],false),(57421771435671756,4,[0,4,2],false),(6148820867675914240,4,[1,2,3],false),(3689292520605548544,4,[0,3,2],false),(1085086035472220160,4,[0,1,3],false),(71776119077928960,4,[1,0,2],false),(3674993371882992384,3,[0,4,2],false),(1080880403494997760,3,[0,4,1],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_18
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(2,[]),(4,[]),(1,[]),(5,[]),(3,[]),(8,[]),(9,[]),(0,[]),(12,[]),(6,[]),(11,[]),(13,[]),(10,[]),(0,[(1,1,2)]),(14,[]),(0,[(1,0,3)]),(17,[]),(15,[]),(13,[(1,0,1)]),(0,[(1,1,2),(3,0,4)]),(0,[(2,1,2)]),(18,[]),(0,[(1,0,2)]),(0,[(1,2,3),(1,1,2)]),(16,[]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,0,3),(2,1,2)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,2,3),(1,0,3),(1,1,2)]),(0,[(1,0,1)]),(0,[(1,2,3),(1,0,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,7,9,11,13,15,17,18,19,20,22,24,25],[0,2,4,6,8,10,12,14,16,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,128,512,2048,8192,32768,131072,262144,524288,1048576,4194304,16777216,33554432]
def s30_QM : List Nat := [1,4,16,64,256,1024,4096,16384,65536,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 34 34 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,2,6,7,4,5,9,1,3,8,12,14,16,10,19,13],[17,20,11,21,35,15,34,18,22,23,24,28,29,30,31,33],[26,27,41,43,44,32,36,37,38,39,40,42,25]]
def s30_d_5:=[[w1,w11,w3,w86,w2],[w1,w11,w6,w9,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 36 [0x5b3b0e03b1e07722,0x6633c5b232635b3b,0x3c5b3c7277263c22,91]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 2 = s30_d_5.length := rfl
def s30_d_6:=[[w27,w1,w11,w3,w2],[w30,w1,w0,w3,w6,w2],[w66,w1,w4,w0,w3,w2],[w66,w1,w0,w11,w3,w2],[w78,w1,w4,w0,w3,w2],[w1,w4,w0,w3,w86,w2],[w1,w4,w0,w222,w2],[w1,w4,w0,w6,w9,w2],[w1,w199,w0,w3,w2],[w1,w0,w11,w3,w6,w2],[w1,w11,w3,w9,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 2) (nx := s30_x_5) (decHints s30_P 299 [0x3e03b5e0bb5e0700,0xb3b3b1e03b2e05e2,0x2202022323b3bcbc,0x7073321c6260e21c,0xabab1c5b7b221c30,0x665025e07040e05b,0x43e0204006b996b5,0x6027024e06b60340,0x21e026b0b0b6b1e,0x7e06b606b060333e,0x32b002c992c1771,0x1717112c2c034b0e,0xa0e033e0a6e0bb00,0xe421e4de12b99a2b,0x155a2e6a6e31e423,0xb22339b3631d2b13,0x7714c3552b7374c5,0x44de12b4c2b4c71,0x2e6a6e31e423e404,0x632230c636230e2a,0xc30db070737339b,0xcdb62260c0600e6,0x6639b631e0db0b0b,0xfbae0fb3cb31e020,0x1e0fb0fb2e6072e0]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 11 = s30_d_6.length := rfl
def s30_d_7:=[[w22,w1,w4,w0,w3,w2],[w27,w1,w4,w0,w3,w2],[w30,w1,w0,w3,w2],[w56,w1,w4,w0,w3,w2],[w1,w4,w52,w0,w3,w2],[w1,w4,w0,w10,w3,w2],[w1,w4,w0,w11,w3,w2],[w1,w4,w0,w3,w6,w2],[w1,w4,w0,w3,w7,w2],[w1,w4,w0,w3,w9,w2],[w1,w0,w11,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 11) (nx := s30_x_6) (decHints s30_P 610 [0x71801e10d41101e1,0xe190e1511710101,0xe23220e1a115be1a,0x5a2e31e5a2e21e50,0x50e0ecbe0700a2e,0x5e1076e0a0e090e,0xa1e072e0aae0bb1e,0x880808078080803e,0xb27b29b270078b80,0xb8b0707707078b2a,0x110e08b8b7bab8b7,0xe1fc61e1711e0718,0x1100a0e190e1551,0x800804006e100101,0x3033030348088080,0x12e011010a2e6a0,0x4000e12121212120,0x4480880480880080,0x20e420e454741e07,0x30ac303034420e4,0x73e072e0ac2e64b,0x4b05fe031313131,0x30e030e052e075e,0xebebaaebeb0030e,0x2e012e070e04040e,0x83e00b20b26262bc,0x40e040e040e045e0,0x60e052e070074e0,0x10b2e60090e00b0e,0x12e5115113131212,0x539b28c62a1b11ba,0x61b246024602521e,0x2b730e57c551b62,0xe11b1b3a1b30db73,0xb2b9a92b0e1b2e50,0x4141e54b00208801,0x4005c2ab27b410e,0x880488480080e08,0x4b00740074050548,0x5c2e50e04b04b05c,0x7c555e04490e47b4,0x6c3cb3dc2e0100e5,0x7004b03fe09c1e0,0x6c06c2e5072e075e,0x37bb00770090e0,0x8700b30b3638c3cc,0x60b070770779c07,0xb0b60b00b00b0b06,0xb0b60]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 11 = s30_d_7.length := rfl
def s30_d_8:=[[w1,w4,w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 11) (nx := s30_x_7) (decHints s30_P 46 [0xb7c579bec78ccdc8,0xd87bc89cfc71e95b,0x97578c7998998580,0x9959959979]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 4372242348607624
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s31_B s21_B s21_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,7,11,15,16,17,18,19],[0,1,2,4,5,6,8,9,10,12,13,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,128,2048,32768,65536,131072,262144,524288]
def s31_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,8192,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4:=[[w1,w4,w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 2853146775397100
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s32_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (1085102592571150095,7,[0,1,4,3],false) := mkSlice (w := 0) s32_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (187647121205930,4,[2,1,3],false) := mkSlice (w := 1) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s32_B s4_B s4_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false),(1085102592571150095,7,[0,1,4,3],false),(71777214294589695,6,[0,1,2,4],false),(281470681808895,5,[0,2,1,3],false),(17361641481138401520,4,[0,1,3,4],false),(2459565876494606882,4,[2,3,4],false),(217020518514230019,4,[0,3,4],false),(47851476196393130,4,[1,2,4],false),(14355442858917939,4,[0,2,4],false),(187647121205930,4,[2,1,3],false),(16557098929935,4,[0,1,3],false),(4222189076152335,3,[0,1,4],false),(264913582878960,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(6,[]),(3,[]),(5,[]),(2,[]),(10,[]),(9,[]),(2,[(1,1,3)]),(4,[]),(12,[]),(1,[]),(11,[]),(0,[]),(7,[]),(9,[(1,0,2)]),(0,[(1,0,3)]),(5,[(1,0,1)]),(1,[(1,1,2)]),(0,[(1,2,3),(1,0,3)]),(0,[(1,0,3),(3,2,4)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,2,3),(1,0,3),(1,1,2)]),(0,[(1,2,3)]),(0,[(2,0,3)]),(1,[(1,2,3)]),(0,[(1,0,3),(1,1,2),(3,2,4)]),(0,[(1,2,3),(1,1,2)]),(1,[(1,2,3),(1,1,2)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(1,0,3),(1,2,4)]),(0,[(1,0,3),(1,0,2)]),(0,[(1,1,2),(1,4,3)]),(0,[(2,0,3),(1,1,2)]),(0,[(1,0,3),(1,2,3),(3,2,4)]),(0,[(1,2,3),(3,0,4)]),(1,[(1,1,3)]),(0,[(1,1,2),(3,0,4)]),(1,[(2,1,2)]),(2,[(3,2,3)]),(10,[(1,1,2)]),(10,[(2,1,2)]),(0,[(1,1,2),(1,0,4)]),(2,[(1,2,3)]),(10,[(0,0,2)]),(1,[(1,1,2),(3,3,4)]),(2,[(3,2,3),(1,4,1)]),(0,[(1,1,2),(2,4,3)]),(1,[(2,1,2),(3,4,0)]),(2,[(1,2,3),(0,0,4)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,6,7,9,13,17,19],[1,4,12,15,16,18,21,23,25,27])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,32,64,128,512,8192,131072,524288]
def s32_QM : List Nat := [2,16,4096,32768,65536,262144,2097152,8388608,33554432,134217728]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 50 50 1023 9 10 1024 (ofL [1127000493261825,1049601]) (ofL [1152921504606846975,1073741823]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,5,1,2,3,7,6,9,11,14,8,4,13,15,10,16],[12,18,19,30,17,20,21,51,22,23,24,25,53,26,27,28],[29,52,55,60,68,32,50,58,59,61,67,73,75,76,31,33],[34,56,57,62,66,35,54,64,65,72,74,79,87,36,37,63],[69,70,71,78,85,88,89,38,40,41,42,77,83,84,86,90],[91,92,95,96,39,44,45,46,80,81,82,43,47,48,49,93],[94]]
def s32_d_3:=[[w127,w34,w9,w2],[w127,w9,w13,w14],[w25,w189,w9,w2],[w1,w9,w123,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 4 = s32_d_3.length := rfl
def s32_d_4:=[[w125,w34,w1,w9,w2],[w125,w1,w9,w13,w14],[w127,w3,w9,w2,w13],[w128,w25,w4,w9,w2],[w128,w4,w9,w14],[w76,w25,w43,w1,w2],[w25,w177,w1,w9,w2],[w25,w190,w4,w9,w2],[w25,w1,w115,w9,w2],[w25,w1,w9,w89,w2],[w25,w1,w9,w2,w124],[w160,w1,w4,w9,w2],[w160,w1,w115,w9,w2],[w248,w1,w9,w89,w2],[w34,w43,w1,w9,w2],[w34,w1,w153,w9,w2],[w43,w1,w9,w2,w123],[w43,w1,w9,w13,w14],[w62,w1,w9,w13,w14],[w189,w4,w3,w9,w2],[w1,w4,w304,w9,w2],[w1,w4,w9,w371,w2],[w1,w4,w9,w89,w14],[w1,w3,w9,w124,w13],[w1,w224,w9,w2,w13],[w1,w153,w9,w13,w14],[w1,w9,w89,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 4) (nx := s32_x_3) (decHints s32_P 23 [0x86c1c7881bccb01,0x78cb90106c11cbc]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 27 = s32_d_4.length := rfl
def s32_d_5:=[[w125,w1,w3,w9,w2,w13],[w47,w1,w9,w2,w14],[w126,w25,w1,w4,w9,w2],[w126,w1,w4,w9,w14],[w128,w4,w3,w9,w2],[w76,w25,w1,w4,w9,w2],[w76,w43,w1,w4,w3,w2],[w25,w43,w1,w9,w2],[w25,w1,w4,w105,w9,w2],[w25,w1,w4,w9,w2,w234],[w25,w1,w9,w2,w13],[w34,w1,w4,w0,w2,w14],[w34,w1,w4,w0,w2,w65],[w34,w1,w4,w0,w13,w14],[w34,w1,w4,w9,w2],[w34,w1,w4,w9,w2,w13],[w34,w1,w0,w7,w2,w13],[w34,w1,w0,w2,w13,w14],[w34,w1,w0,w2,w13,w65],[w34,w1,w0,w13,w14],[w34,w1,w9,w2,w13],[w43,w1,w4,w9,w2,w14],[w43,w1,w3,w9,w2,w13],[w12,w1,w4,w9,w14],[w62,w1,w4,w9,w2,w14],[w62,w1,w0,w3,w2,w13],[w62,w1,w0,w3,w2,w65],[w62,w1,w0,w3,w13,w14],[w177,w1,w4,w3,w9,w2],[w138,w0,w3,w2,w13],[w190,w4,w3,w9,w2],[w1,w4,w115,w3,w9,w2],[w1,w4,w3,w9,w89,w2],[w1,w4,w3,w9,w2,w124],[w1,w4,w54,w9,w2],[w1,w4,w105,w9,w14],[w1,w4,w9,w2,w123],[w1,w4,w9,w2,w13,w14],[w1,w4,w9,w2,w14,w65],[w1,w4,w9,w13,w14],[w1,w115,w3,w9,w2],[w1,w0,w3,w224,w2,w13],[w1,w144,w3,w2,w13],[w1,w3,w153,w9,w2,w13],[w1,w3,w9,w89,w2],[w1,w9,w2,w13,w14],[w1,w9,w13,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 27) (nx := s32_x_4) (decHints s32_P 384 [0x900512e0bccb0d01,0x88010e022710e917,0x8789818780011877,0xec1e1bd181e1871c,0x4b0807c107c10cc0,0xc84b888c004b809d,0x1080dc1c1b1070f7,0xe050104b06d01b7d,0xc0050e0881e4bfd1,0xe0c0e02200500c0,0x75d5d1e035e05cd0,0x20c0c051e5d03007,0xbcdd1e0c2e0551,0xc10d0120fc60f181,0xe079007150191cdf,0x2e426d019c0e09c2,0xaaca1fac3e01e200,0xfa0e7aa1f777d32f,0xfed20dc8ec0ccc1,0x70e9080100d8c1b5,0x78bd191100220100,0x4b091f170e12d1ed,0x110051e0509d02e,0xbb0bb90e051e011e,0xc0e050010fc0701e,0x8dc1fa0e92e0889,0x2000e40420fd1e10,0x98dd1d206c91e01e,0x112d1840f81178,0xe021177199199179,0xb9bb9bb77bbbb051,0x3c7cb71d9bb9bb9b,0xe00e5117]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 47 = s32_d_5.length := rfl
def s32_d_6:=[[w47,w138,w0,w3,w2],[w47,w1,w0,w3,w2,w13],[w47,w1,w0,w3,w2,w14],[w47,w1,w0,w3,w13],[w47,w1,w144,w3,w2],[w47,w1,w3,w9,w2],[w126,w1,w4,w3,w9,w2],[w76,w1,w4,w3,w9,w2],[w25,w1,w4,w9,w2],[w25,w1,w0,w3,w2,w13],[w33,w1,w4,w0,w3,w13],[w33,w1,w0,w3,w13],[w34,w1,w4,w0,w3,w2],[w34,w1,w4,w0,w3,w2,w13],[w34,w1,w0,w3,w2,w13],[w43,w1,w4,w3,w9,w2],[w12,w1,w4,w0,w3,w14],[w12,w1,w4,w3,w9,w2],[w62,w1,w4,w0,w3,w2],[w62,w1,w4,w0,w3,w2,w14],[w138,w4,w0,w3,w2],[w1,w300,w0,w3,w2],[w1,w4,w141,w0,w3,w2],[w1,w4,w0,w3,w54,w2],[w1,w4,w0,w3,w2,w123],[w1,w4,w0,w3,w2,w13,w14],[w1,w4,w0,w3,w2,w13,w65],[w1,w4,w0,w3,w2,w14,w65],[w1,w4,w0,w3,w2,w65],[w1,w4,w0,w3,w13,w14],[w1,w4,w144,w3,w2],[w1,w4,w3,w105,w9,w2],[w1,w4,w3,w9,w75,w2],[w1,w4,w3,w9,w2,w13],[w1,w4,w3,w9,w2,w234],[w1,w4,w9,w2,w14],[w1,w141,w0,w3,w2],[w1,w0,w3,w7,w2,w13],[w1,w0,w3,w2,w13,w14],[w1,w0,w3,w2,w13,w65],[w1,w0,w3,w13,w14],[w1,w3,w9,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 47) (nx := s32_x_5) (decHints s32_P 1213 [0xf5e022f24e0400,0xe23e03e41e0241e2,0xf20000f400643e01,0x44340421e0120061,0xe053ce05e2001e43,0xcb0146466360611,0xfe03030e01212310,0x3e4041e0241e2304,0x61f3e029e01e23e0,0x3e03e4041e0241e2,0xd04d1e0506fe01e2,0x14d994d194d774d4,0x7817710e0cb00200,0x1102217007087078,0x811776c87812f8aa,0x10911b11aa1771c7,0x1fbfb1001141fe1f,0xda7c91f91a0e911a,0x3b5e04b2e01a5e16,0xb4b4b04b4e031f00,0x1b4b1b4b1b4b4b1,0xcdccc0e08c007d2e,0x51e0202040407c6,0xc020e404251f030e,0xe030e0335e022008,0xe010100e60610661,0x10e057e300110032,0x15101e601e60161e,0x7b447b50501e101,0xb3e08d2aa20e0305,0xf051e0e0f07b00e7,0x1e03300ec00cd0b1,0x447b08d40fdd059d,0x3e0533559c27727b,0x60f5b1f0e7b57b7b,0x5550ffc5e0fe0f55,0xa30f81b800509c0,0xf01811f13e03b080,0x7d1e030f830f030,0x36d8070f200ed00a,0x10060611e0315036,0x501911b130e00d0,0x90e071a11e021f01,0xd1020e010e079,0x5e02aa202dad44ad,0x1f3e01d00ad0adad,0x41e20e0400fd02d0,0xf5e022e01e41e02,0x241e27e01e26e00,0x7e03ae0341e3041e,0x6146460662e01e2,0x1123032e01010306,0x33e0464660617e02,0x303012120021f010,0x50e0202e404242e0,0x20031f020e0352e0,0x3010f1d05037e01e,0xd05008d01d2e0ec0,0x8b00e8b0e0eca0f2,0xd00500d0f048b48b,0x6b60e08d0a2a2002,0x103c00e6b06b6b0,0xf03c01f0e050032e,0x3040f0e03c3c00b0,0x3e4041e0241e26e0,0x1e26e061f3e022e0,0x1bd191b11b1981e0,0x1052f1f1f0cc878,0x120103b13b011871,0xe1a1170e190f181,0x1baaf0faf0ff0f0,0xe072202007a0a2e,0x1eab00ab9017a1a7,0x8c0e05001bab1b,0x10f0201012e0ed07,0xa8a8cddd5e0b0f,0xaad1faacac7a0eac,0xf0a077dc02f1ba1b,0x70e1a1a0e1771180,0xb2c772c2c02c1b0a,0x1b2c2c12c91b2c11,0x10f070f0701b2c2c,0xd1cb081f71fb0f,0x1c7790f1fd00a0f0,0x11e60e012173bfb1,0x1e11e301e60161e,0xe3011511e00e3055,0x3d403d03d3d30301,0x4e0220270e03d3d0,0x30050e030e05009d,0x51464636630e6100,0x330121231131171f,0x551e033fc50e30,0xf5548b41e8b58b8b,0x9c050557272d0fd0,0x16b6b66b14e09c5,0xb66b66b66b06b565,0xc1505181f53c5066,0xf505503c13c13c13,0xab0e51e00e50e350,0xab19919ab77abab0,0x81f71f5500e19ab9,0x177160f505505150,0xe07bc742f]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 42 = s32_d_6.length := rfl
def s32_d_7:=[[w47,w1,w4,w0,w3,w2],[w47,w1,w0,w3,w2],[w25,w1,w4,w0,w3,w2],[w33,w1,w4,w0,w3,w2],[w12,w1,w4,w0,w3,w2],[w1,w79,w4,w0,w3,w2],[w1,w4,w0,w3,w7,w2],[w1,w4,w0,w3,w2,w13],[w1,w4,w0,w3,w2,w14],[w1,w4,w3,w9,w2],[w1,w0,w3,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 42) (nx := s32_x_6) (decHints s32_P 650 [0x4e060f41e05b41e0,0x2b7e03b21e0d1f2,0x41e0241e2004040e,0xe020e020e031e430,0xe01e23e03001ccb9,0xf20bd20bc40eb42,0xeb4eb22b1ccb1e0c,0x4eb30ebeb4eb02eb,0x20c0f27cc0f03eb6,0x40e040e0306c0321,0xe0fd3e020e023e0,0x41e0241e2041e03,0x22e0dc6e022e01e4,0x40e31e01e21e0cc0,0x3331fed330060e3,0xb3320e3132370f03,0xe0b0161e10661e00,0x32e01010361e3060,0x301e0b00e30ec38c,0x341e30033000e313,0x23313222b2b3360e,0x120443e0330d3002,0x201e30664602614,0x12fc10300333e02,0x40e03309d303232,0xe3041e0241e23e04,0x20e020e0eb0e0341,0xe01e27e037e037e0,0x1e024c4c44c204c5,0x4c44c004c041e04c,0x9e010f9e020f2e04,0x20f220f2002020f,0xb4642b030e080f7e,0x42b022b2b42b2602,0xb442b2b364302b2b,0x129b09b210442b2,0xb0030050dc010f05,0x9b211f9b02e31cc,0x9b9b229b9b223212,0xf2d008c3000f1d0,0x10db61e08d40f008,0xdb0e0b01dbdb6db,0xdb46dbdb3db66db3,0xf1d2e010fb046db,0xf009d36c041fa0f0,0xb0b09c50f0080f01,0xb130b00b0b90f0bf,0xbfb21fbfb21fb31f,0x5c1b1e02e300300f,0xc1b5c5c05c0e0b00,0xb01b5c1b5c1b5c5,0x11f0dd0f1f00cc00,0xb03b0b0bfc7c051f,0xd21fe1f0b0b090f0,0x62b512b2b62b17d6,0x162b62b366362b2b,0x9b1311359b151f9b,0xf5ec3541fa0f39b1,0x1cebcbcd5b0]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 11 = s32_d_7.length := rfl
def s32_d_8:=[[w1,w4,w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 11) (nx := s32_x_7) (decHints s32_P 36 [0x5b0b3b5b1e3b1e5b,0x6d0b1e3b1e5b0b1e,0xbdcbbc8c7d7c0b6c,0x1e3b0b3b3bdc3b0b,0x1c0bcc0b]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def stop_T : Nat := 393766931115933776
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,0,4),(3,4,12),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,9,[2,1,3,0,4],false) := mkSlice (w := 32) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,9,[4,2,1,3,0],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,9,[5,2,0,4,3],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,8,[2,5,4,1,0],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294901760,7,[1,2,0,3],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462598732840960,7,[1,2,0,3],false) := mkSlice (w := 48) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71777214277877760,6,[2,4,0,1],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1229782938247303441,6,[5,4,2,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914689804861440,6,[1,2,4,3],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (16711935,6,[4,2,1,0],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (12297829382473034410,5,[2,5,3,1,4],false) := mkSlice (w := 1) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (252645135,5,[4,1,3,0],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3674993371882992384,5,[5,2,0,4],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4919131752989213764,5,[5,4,2,3],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14699973487531969536,5,[5,2,0,4],false) := mkSlice (w := 10) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757395255531667456,5,[2,3,0,4],false) := mkSlice (w := 34) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085102592318504960,5,[4,1,3,0],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (2459565876494606882,4,[2,5,4,3],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (11574427654092267680,4,[5,3,1,4],false) := mkSlice (w := 5) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (47851476196393130,4,[2,5,4,1],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14355442858917939,4,[2,4,0,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (57421771435671756,4,[2,5,4,0],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (67555025218437360,4,[0,1,4,5],true) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,1,3,4],false) := mkSlice (w := 33) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (50529027,4,[4,3,0],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1224997790627664128,4,[5,4,2],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (983055,4,[4,1,0],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (252641280,4,[1,3,0],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (16711680,4,[2,1,0],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3674993371027341312,4,[2,0,4],false) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (4899991162510656512,4,[5,4,2],false) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (4919131751843889152,4,[2,4,3],false) := mkSlice (w := 34) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (14699973484109365248,4,[2,0,4],false) := mkSlice (w := 42) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4222189075169280,4,[4,1,0],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (6148820866244280320,4,[1,2,3],false) := mkSlice (w := 48) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (3689292519746568192,4,[0,2,3],false) := mkSlice (w := 48) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (1085086035219578880,4,[1,3,0],false) := mkSlice (w := 48) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (71776119061217280,4,[2,1,0],false) := mkSlice (w := 48) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (2314885530818453536,3,[5,4,3],false) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (45036683478958240,3,[5,4,1],false) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (47851476185251840,3,[2,4,1],false) := mkSlice (w := 33) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (3342387,3,[4,2,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (57421771422302208,3,[2,4,0],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,9,[2,1,3,0,4],false),(4294967295,9,[4,2,1,3,0],false),(3689348814741910323,9,[5,2,0,4,3],false),(71777214294589695,8,[2,5,4,1,0],false),(4294901760,7,[1,2,0,3],false),(18446462598732840960,7,[1,2,0,3],false),(71777214277877760,6,[2,4,0,1],false),(1229782938247303441,6,[5,4,2,3],false),(6148914689804861440,6,[1,2,4,3],false),(16711935,6,[4,2,1,0],false),(12297829382473034410,5,[2,5,3,1,4],false),(252645135,5,[4,1,3,0],false),(3674993371882992384,5,[5,2,0,4],false),(4919131752989213764,5,[5,4,2,3],false),(14699973487531969536,5,[5,2,0,4],false),(14757395255531667456,5,[2,3,0,4],false),(1085102592318504960,5,[4,1,3,0],false),(2459565876494606882,4,[2,5,4,3],false),(11574427654092267680,4,[5,3,1,4],false),(47851476196393130,4,[2,5,4,1],false),(14355442858917939,4,[2,4,0,5],false),(57421771435671756,4,[2,5,4,0],false),(67555025218437360,4,[0,1,4,5],true),(12297829379609722880,4,[2,1,3,4],false),(50529027,4,[4,3,0],false),(1224997790627664128,4,[5,4,2],false),(983055,4,[4,1,0],false),(1431633920,4,[1,2,3],false),(858980352,4,[0,2,3],false),(252641280,4,[1,3,0],false),(16711680,4,[2,1,0],false),(3674993371027341312,4,[2,0,4],false),(4899991162510656512,4,[5,4,2],false),(4919131751843889152,4,[2,4,3],false),(14699973484109365248,4,[2,0,4],false),(4222189075169280,4,[4,1,0],false),(6148820866244280320,4,[1,2,3],false),(3689292519746568192,4,[0,2,3],false),(1085086035219578880,4,[1,3,0],false),(71776119061217280,4,[2,1,0],false),(2314885530818453536,3,[5,4,3],false),(45036683478958240,3,[5,4,1],false),(47851476185251840,3,[2,4,1],false),(3342387,3,[4,2,0],false),(57421771422302208,3,[2,4,0],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(7,[]),(13,[]),(11,[]),(25,[]),(10,[]),(27,[]),(26,[]),(8,[]),(4,[]),(3,[]),(14,[]),(24,[]),(19,[]),(22,[]),(20,[]),(15,[]),(18,[]),(29,[]),(30,[]),(17,[]),(28,[]),(9,[]),(33,[]),(2,[]),(1,[]),(31,[]),(0,[]),(6,[]),(29,[(1,0,1)]),(5,[]),(27,[(1,0,2)]),(23,[]),(4,[(1,1,2)]),(26,[(0,0,1)]),(32,[]),(43,[]),(40,[]),(41,[]),(4,[(1,0,3)]),(16,[]),(21,[]),(4,[(1,2,3)]),(26,[(2,0,1)]),(4,[(1,0,3),(1,2,3)]),(4,[(1,0,3),(1,2,3),(1,1,2)]),(4,[(1,0,3),(1,1,2)]),(4,[(1,2,3),(1,1,2)]),(24,[(0,0,1)]),(3,[(1,0,4)]),(28,[(1,0,1)]),(35,[]),(4,[(1,2,3),(3,1,4)]),(39,[]),(4,[(1,0,3),(1,2,4)]),(4,[(1,0,3),(1,1,4)]),(4,[(1,0,3),(3,1,4)]),(2,[(3,1,3)]),(36,[]),(3,[(1,4,0),(0,5,2)]),(0,[(1,0,3)]),(5,[(1,1,2)]),(7,[(0,1,2)]),(3,[(2,2,4)]),(2,[(1,1,2)]),(3,[(2,2,3)]),(4,[(1,1,3)]),(26,[(0,0,2)]),(5,[(1,0,3),(1,2,3),(1,1,2)]),(2,[(0,3,4)]),(3,[(3,0,4)]),(1,[(1,1,4)]),(3,[(0,2,3)]),(3,[(0,2,4)]),(5,[(1,0,3)]),(2,[(3,2,3)]),(34,[]),(42,[]),(4,[(2,1,2)]),(9,[(1,1,3)]),(26,[(2,0,2)]),(5,[(1,0,3),(1,1,2)]),(4,[(1,2,1),(1,0,3),(2,4,3)]),(3,[(3,0,2)]),(4,[(2,0,3)]),(2,[(1,2,1),(0,5,3)]),(3,[(1,0,4),(2,2,3)]),(4,[(1,2,1),(1,4,3)]),(5,[(1,0,3),(1,2,3)]),(2,[(0,1,3)]),(2,[(3,1,4)]),(5,[(1,2,3)]),(1,[(1,3,4),(1,1,4)]),(3,[(0,4,2),(1,5,0)]),(4,[(1,0,3),(2,1,2)]),(2,[(2,1,2)]),(3,[(1,0,4),(0,2,3)]),(4,[(1,0,2),(2,4,1)]),(4,[(2,0,3),(1,1,2)]),(5,[(1,0,3),(3,1,4)]),(1,[(1,2,3),(1,3,4),(1,1,4)]),(0,[(2,0,3)]),(2,[(2,3,4)]),(27,[(2,0,2)]),(3,[(0,3,2),(1,0,5)]),(44,[]),(2,[(1,2,4)]),(2,[(2,1,4)]),(4,[(1,0,2)]),(30,[(1,0,2)]),(0,[(1,2,3),(1,0,3)]),(1,[(1,4,1),(1,5,3)]),(1,[(1,4,1),(2,5,3)]),(1,[(1,4,3),(3,1,5)]),(2,[(3,1,4),(3,5,3)]),(4,[(1,2,1),(2,4,3)]),(5,[(1,2,3),(1,1,2)]),(5,[(1,2,3),(3,1,4)]),(1,[(1,4,1),(1,2,3),(2,5,3)]),(38,[]),(0,[(1,2,3)]),(1,[(1,3,4)]),(2,[(1,1,4)]),(35,[(0,0,1)]),(0,[(1,3,2),(3,0,5)]),(1,[(1,2,3),(1,1,4)]),(1,[(2,4,3),(1,5,1)]),(1,[(3,3,4),(1,1,4)]),(2,[(1,2,4),(0,1,3)]),(5,[(1,0,3),(1,1,4)]),(0,[(1,1,2),(1,2,3),(1,0,3)]),(3,[(1,4,0),(0,5,2),(0,3,2)]),(0,[(1,0,2)]),(1,[(1,1,3)]),(1,[(2,1,4)]),(3,[(3,0,3)]),(4,[(1,0,1)]),(29,[(2,0,1)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(3,0,5)]),(1,[(1,2,3),(1,3,4)]),(1,[(1,2,3),(3,1,5)]),(1,[(3,4,1),(1,5,2)]),(2,[(1,2,4),(0,3,4)]),(2,[(2,1,2),(3,2,3)]),(2,[(3,2,1),(3,5,3)]),(1,[(1,2,3),(1,4,5),(0,6,0)]),(1,[(1,2,3),(2,1,3),(3,1,5)]),(1,[(1,4,1),(1,4,3),(2,5,3)]),(4,[(1,2,1),(1,2,3),(2,4,3)]),(4,[(1,2,3),(1,0,3),(3,2,5)]),(5,[(1,2,3),(1,0,3),(3,2,5)]),(0,[(1,1,2)]),(0,[(2,0,2)]),(1,[(0,1,4)]),(1,[(1,2,3)]),(1,[(2,1,3)]),(1,[(3,1,4)]),(1,[(3,3,4)]),(2,[(1,3,4)]),(3,[(1,0,3)]),(5,[(2,0,3)]),(28,[(3,0,1)]),(35,[(0,0,2)]),(38,[(1,0,1)]),(0,[(1,1,2),(2,0,2)]),(0,[(2,0,2),(1,5,3)]),(0,[(3,3,0),(1,5,1)]),(1,[(1,1,4),(2,1,4)]),(1,[(1,2,3),(0,4,5)]),(1,[(1,2,3),(1,1,5)]),(1,[(1,2,3),(1,4,5)]),(1,[(1,2,3),(2,1,3)]),(1,[(1,2,3),(2,4,5)]),(1,[(1,2,3),(3,1,4)]),(1,[(1,2,3),(3,4,5)]),(1,[(1,3,4),(3,1,4)]),(1,[(2,1,3),(1,5,4)]),(1,[(2,4,1),(1,5,3)]),(2,[(0,1,3),(1,2,5)]),(2,[(1,2,1),(3,5,3)]),(2,[(1,2,4),(1,1,2)]),(2,[(2,1,4),(0,3,4)]),(2,[(3,1,3),(1,5,2)]),(2,[(3,2,3),(1,5,1)]),(3,[(0,3,2),(1,4,5)]),(3,[(1,4,3),(0,5,2)]),(3,[(3,0,4),(3,5,2)]),(4,[(1,0,3),(3,2,4)]),(5,[(1,0,3),(1,2,4)]),(5,[(2,0,3),(1,1,2)]),(0,[(1,1,2),(2,0,2),(1,6,3)]),(1,[(1,2,3),(0,4,5),(1,6,1)]),(1,[(1,2,3),(1,3,4),(3,1,4)]),(1,[(1,2,3),(2,1,3),(1,6,4)]),(1,[(1,2,3),(2,4,5),(1,6,1)]),(1,[(1,4,1),(1,4,3),(3,1,6)]),(1,[(1,4,3),(1,2,3),(0,4,6)]),(1,[(1,4,3),(1,2,3),(3,4,6)]),(1,[(2,4,1),(1,5,3),(1,2,3)]),(37,[]),(1,[(2,0,3)]),(3,[(0,3,4)]),(3,[(1,3,4)]),(3,[(2,3,4)]),(3,[(3,3,4)]),(4,[(2,0,1)]),(4,[(2,0,2)]),(25,[(2,0,1)]),(29,[(1,0,2)]),(0,[(1,3,2),(0,5,4)]),(0,[(2,0,2),(3,5,4)]),(1,[(1,1,3),(1,1,4)]),(1,[(1,2,3),(2,1,4)]),(1,[(1,3,4),(2,0,3)]),(1,[(1,3,4),(2,1,4)]),(1,[(2,0,3),(1,1,4)]),(1,[(2,1,3),(1,1,4)]),(1,[(2,4,3),(3,5,1)]),(1,[(3,3,0),(2,5,2)]),(1,[(3,4,1),(3,5,0)]),(2,[(1,2,4),(0,5,3)]),(2,[(1,2,4),(3,1,5)]),(2,[(1,2,4),(3,2,3)]),(2,[(3,2,1),(3,5,4)]),(3,[(0,2,3),(0,2,4)]),(3,[(0,3,2),(2,4,5)]),(3,[(0,4,3),(1,5,0)]),(3,[(0,4,3),(3,5,2)]),(3,[(1,3,4),(0,2,3)]),(3,[(2,2,3),(0,2,3)]),(3,[(2,4,3),(3,5,2)]),(3,[(3,0,3),(3,5,2)]),(3,[(3,3,2),(1,5,0)]),(3,[(3,3,4),(0,2,3)]),(4,[(1,0,3),(0,4,1)]),(4,[(1,1,2),(2,0,1)]),(4,[(1,1,2),(2,0,2)]),(4,[(1,1,3),(1,1,2)]),(4,[(1,2,1),(2,0,4)]),(4,[(2,0,1),(1,2,4)]),(4,[(2,0,1),(1,4,3)]),(4,[(2,0,3),(1,1,4)]),(4,[(2,0,3),(2,1,2)]),(5,[(1,0,3),(3,2,4)]),(5,[(1,2,3),(1,1,4)]),(0,[(1,3,2),(0,5,4),(1,0,6)]),(0,[(1,3,2),(0,5,4),(3,0,6)]),(1,[(1,2,3),(0,4,5),(3,6,0)]),(1,[(1,2,3),(1,3,4),(2,1,4)]),(1,[(1,2,3),(1,4,5),(3,1,6)]),(1,[(1,2,3),(2,1,3),(1,1,4)]),(1,[(1,2,3),(2,4,5),(3,1,5)]),(1,[(1,2,3),(3,1,5),(1,6,4)]),(1,[(1,3,4),(2,0,3),(1,1,4)]),(1,[(1,4,1),(1,2,3),(0,5,6)]),(1,[(1,4,1),(3,4,1),(1,6,2)]),(1,[(1,4,3),(1,2,3),(3,1,5)]),(1,[(1,4,3),(1,2,3),(3,1,6)]),(2,[(1,2,1),(1,2,4),(0,5,3)]),(2,[(1,2,4),(0,5,3),(0,1,6)]),(2,[(1,2,4),(0,5,3),(2,1,6)]),(3,[(0,3,2),(2,4,5),(1,0,5)]),(3,[(0,4,2),(0,3,2),(1,0,6)]),(3,[(0,4,2),(0,3,2),(1,4,6)]),(3,[(0,4,2),(0,3,2),(1,5,6)]),(3,[(1,4,3),(0,5,2),(2,0,6)]),(4,[(1,2,1),(1,0,3),(2,4,5)]),(4,[(3,2,1),(1,0,3),(2,5,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,6,18,21,36,37,45,46,47,49,50,52,53,54,56,58],[1,2,5,7,14,30,32,33,42,43,48,51,55,57,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,64,262144,2097152,68719476736,137438953472,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,4503599627370496,9007199254740992,18014398509481984,72057594037927936,288230376151711744]
def stop_QM : List Nat := [2,4,32,128,16384,1073741824,4294967296,8589934592,4398046511104,8796093022208,281474976710656,2251799813685248,36028797018963968,144115188075855872,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 270 270 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,4,6,7,3,14,18,19,5,16,29,11,15,23],[13,8,9,12,21,26,31,33,17,10,39,35,37,42,22,44],[45,46,47,38,36,56,50,52,30,49,54,20,32,55,24,43],[59,57,28,51,61,66,87,65,68,53,62,63,70,278,276,282],[296,74,78,286,302,314,27,58,279,280,281,290,295,312,313,315],[329,335,41,64,69,72,81,82,271,275,277,283,287,288,317,330],[331,75,84,88,95,116,270,289,291,292,293,298,300,303,307,311],[328,333,40,85,86,89,90,91,94,272,273,274,284,301,304,306],[309,320,321,323,334,337,25,34,76,77,83,92,93,97,98,99],[100,299,305,308,310,316,318,327,341,344,346,350,375,397,128,285],[294,297,319,322,324,325,326,336,338,343,347,348,365,374,376,378],[382,393,394,395,396,398,399,405,406,60,67,73,106,107,108,109],[111,112,113,114,115,117,118,123,332,339,340,342,345,349,351,352],[353,354,356,357,358,362,366,367,370,371,372,379,383,384,385,387],[389,390,401,404,411,418,424,425,426,438,439,71,96,102,104,110],[122,124,125,126,127,129,130,131,137,146,355,361,363,364,368,369],[373,377,380,381,386,391,392,400,402,403,408]]
def stop_d_4:=[[w55,w17,w6,w8,w5],[w31,w10,w151,w7,w2],[w44,w323,w0,w6,w7],[w44,w0,w151,w7],[w26,w204,w0,w8,w5],[w1,w320,w0,w7,w2],[w0,w119,w6,w8,w5],[w0,w338,w6,w7,w2],[w0,w72,w151,w7,w2],[w17,w6,w8,w32,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [0xbbbb5]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 10 = stop_d_4.length := rfl
def stop_d_5:=[[w90,w31,w10,w6,w7,w2],[w90,w44,w0,w6,w7],[w90,w1,w139,w0,w3,w7],[w90,w1,w143,w0,w7,w2],[w90,w0,w72,w6,w7,w2],[w107,w111,w0,w3,w2,w5],[w55,w26,w0,w6,w8,w5],[w55,w1,w17,w3,w8,w5],[w55,w10,w6,w8,w2,w5],[w41,w1,w0,w17,w8,w5],[w169,w0,w6,w7,w2,w5],[w31,w10,w6,w8,w2,w5],[w77,w26,w0,w6,w8,w5],[w108,w1,w0,w6,w8,w5],[w263,w1,w4,w3,w2,w5],[w277,w1,w94,w0,w2,w5],[w19,w26,w3,w8,w32,w5],[w110,w1,w0,w6,w2,w5],[w67,w0,w24,w6,w8,w5],[w282,w0,w3,w8,w46,w5],[w111,w26,w0,w3,w8,w5],[w111,w0,w6,w8,w2,w5],[w283,w0,w3,w46,w2,w5],[w44,w1,w0,w53,w3,w5],[w44,w95,w0,w3,w2,w5],[w44,w18,w0,w6,w7,w5],[w44,w0,w6,w8,w5],[w26,w194,w0,w3,w8,w5],[w26,w116,w0,w6,w8,w5],[w26,w0,w149,w3,w8,w5],[w26,w0,w3,w8,w103,w5],[w26,w0,w6,w8,w32,w5],[w1,w192,w0,w6,w2,w5],[w1,w139,w0,w3,w8,w5],[w1,w57,w0,w6,w8,w5],[w1,w57,w3,w8,w32,w5],[w1,w39,w0,w24,w8,w5],[w1,w143,w0,w8,w2,w5],[w1,w204,w0,w8,w2,w5],[w1,w0,w208,w3,w8,w5],[w1,w0,w53,w3,w152,w5],[w1,w0,w53,w6,w8,w5],[w1,w0,w119,w3,w8,w5],[w1,w0,w17,w6,w8,w5],[w1,w0,w6,w103,w2,w5],[w1,w17,w3,w8,w32,w5],[w191,w0,w6,w8,w2,w5],[w39,w10,w6,w8,w2,w5],[w207,w101,w10,w6,w7,w2],[w207,w72,w6,w7,w2],[w0,w212,w6,w8,w2,w5],[w0,w119,w6,w7,w2,w5],[w0,w149,w6,w8,w2,w5],[w0,w120,w6,w8,w2,w5],[w0,w216,w6,w7,w2,w5],[w0,w217,w6,w7,w2,w5],[w0,w121,w6,w8,w2,w5],[w0,w72,w6,w8,w2,w5],[w0,w17,w10,w6,w8,w5],[w0,w17,w6,w8,w7,w5],[w0,w17,w6,w8,w5],[w0,w10,w24,w6,w8,w5],[w0,w218,w6,w7,w2,w5],[w214,w45,w7,w2,w5],[w121,w6,w8,w2,w5],[w10,w6,w8,w32,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 10) (nx := stop_x_4) (decHints stop_P 167 [0xebbe3fbb4b4bd1f5,0xbbbbb4bf3f1d0df0,0x920ff1fbb5e1fab4,0xb5b2f3bbbb2f1b4b,0xb04f3bb9c3b5c1f1,0xdfbb9921b51b294,0x4b33bb19c9c22389,0x30f33b3b334bbbbb,0x24b93bb1b1b394b2,0x30f04f3b33bab399,0xcbb74bbb92d0f1b2,0x30f30f5194b0ebb1,0x9bb94bbb51930f3b,0xbbb5c7dd5c1b1b5c,0xd99dd5cb2fd0f1b1,0xe95c5cdddd5c5cd,0x31b771c1b333b5dd,0xb3b221e34bbb1b1b,0xbbd0f23b3bbb4b3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 66 = stop_d_5.length := rfl
def stop_d_6:=[[w239,w1,w0,w3,w7,w74,w5],[w61,w135,w1,w0,w3,w2,w5],[w61,w1,w0,w53,w3,w2,w5],[w107,w77,w1,w0,w3,w2,w5],[w107,w1,w0,w3,w32,w2,w5],[w55,w29,w1,w0,w3,w8,w5],[w55,w26,w1,w0,w3,w8,w5],[w55,w1,w0,w6,w8,w2,w5],[w55,w1,w10,w3,w8,w2,w5],[w157,w1,w0,w3,w8,w2,w5],[w157,w1,w0,w3,w7,w2,w5],[w29,w1,w0,w3,w8,w32,w5],[w29,w0,w10,w6,w2,w5],[w129,w133,w1,w4,w3,w2,w5],[w129,w21,w1,w4,w3,w24,w5],[w240,w1,w0,w2,w5],[w20,w28,w1,w53,w7,w2,w5],[w20,w67,w1,w0,w8,w2,w5],[w20,w1,w0,w8,w46,w2,w5],[w162,w4,w0,w17,w6,w2,w5],[w41,w1,w0,w17,w7,w2,w5],[w41,w1,w0,w10,w8,w2,w5],[w41,w1,w0,w8,w2,w5],[w41,w4,w0,w17,w6,w2,w5],[w130,w1,w0,w8,w32,w2,w5],[w168,w0,w6,w7,w2,w5],[w59,w0,w6,w7,w2,w5],[w169,w1,w0,w3,w7,w2,w5],[w27,w0,w6,w8,w2,w5],[w31,w1,w0,w6,w8,w2,w5],[w31,w10,w6,w7,w2,w5],[w134,w1,w0,w6,w7,w2,w5],[w77,w26,w1,w0,w3,w8,w5],[w77,w1,w0,w6,w8,w2,w5],[w28,w264,w1,w7,w2,w5],[w28,w44,w1,w0,w3,w2,w5],[w28,w1,w0,w3,w152,w2,w5],[w28,w1,w0,w6,w8,w2,w5],[w135,w1,w0,w6,w7,w2,w5],[w261,w1,w0,w3,w8,w2,w5],[w173,w1,w0,w3,w8,w2,w5],[w262,w1,w0,w3,w7,w2,w5],[w21,w38,w0,w6,w7,w2,w5],[w108,w1,w0,w3,w8,w5],[w108,w1,w0,w6,w7,w2,w5],[w12,w180,w0,w10,w3,w2,w5],[w12,w284,w0,w10,w3,w2,w5],[w12,w0,w10,w228,w2,w5],[w19,w26,w0,w3,w8,w5],[w19,w1,w0,w6,w8,w2,w5],[w19,w1,w3,w8,w32,w2,w5],[w19,w45,w3,w7,w2,w5],[w279,w1,w3,w8,w2,w5],[w110,w1,w94,w0,w3,w2,w5],[w110,w1,w0,w3,w7,w2,w5],[w110,w1,w0,w3,w2,w5],[w280,w1,w0,w3,w2,w5],[w67,w1,w0,w6,w8,w2,w5],[w67,w0,w6,w8,w2,w5],[w67,w0,w6,w7,w2,w5],[w68,w18,w0,w6,w7,w2,w5],[w68,w0,w6,w8,w2,w5],[w111,w1,w0,w3,w8,w2,w5],[w16,w64,w0,w6,w7,w2,w5],[w16,w0,w102,w7,w2,w5],[w16,w0,w24,w6,w7,w5],[w44,w1,w18,w0,w3,w7,w5],[w44,w1,w0,w3,w8,w5],[w44,w0,w6,w7,w2,w5],[w112,w1,w0,w3,w32,w2,w5],[w112,w0,w3,w46,w2,w5],[w112,w0,w6,w8,w2,w5],[w38,w1,w0,w53,w3,w2,w5],[w38,w95,w0,w3,w2,w5],[w38,w18,w0,w6,w7,w2,w5],[w38,w0,w58,w3,w7,w2,w5],[w38,w0,w3,w46,w2,w5],[w38,w0,w6,w8,w2,w5],[w187,w0,w6,w7,w2,w5],[w26,w1,w116,w0,w3,w8,w5],[w26,w1,w0,w3,w8,w32,w5],[w26,w0,w3,w8,w46,w5],[w26,w0,w6,w8,w5],[w1,w191,w0,w3,w8,w2,w5],[w1,w113,w0,w8,w2,w5],[w1,w293,w0,w3,w2,w5],[w1,w192,w0,w3,w2,w5],[w1,w294,w0,w3,w2,w5],[w1,w94,w0,w6,w2,w5],[w1,w139,w0,w3,w7,w2,w5],[w1,w194,w0,w3,w8,w2,w5],[w1,w95,w0,w3,w8,w2,w5],[w1,w57,w4,w0,w3,w24,w5],[w1,w57,w0,w3,w8,w7,w5],[w1,w57,w0,w3,w8,w5],[w1,w57,w0,w6,w7,w2,w5],[w1,w4,w203,w3,w154,w2,w5],[w1,w4,w0,w97,w3,w24,w5],[w1,w4,w0,w3,w366,w2,w5],[w1,w310,w0,w3,w2,w5],[w1,w39,w0,w24,w7,w2,w5],[w1,w39,w0,w6,w8,w2,w5],[w1,w39,w10,w7,w2,w5],[w1,w143,w0,w7,w2,w5],[w1,w116,w0,w6,w8,w2,w5],[w1,w64,w0,w6,w8,w2,w5],[w1,w205,w0,w6,w7,w2,w5],[w1,w322,w0,w3,w7,w74,w5],[w1,w18,w0,w3,w7,w74,w5],[w1,w0,w325,w3,w7,w2,w5],[w1,w0,w208,w3,w7,w2,w5],[w1,w0,w326,w3,w7,w2,w5],[w1,w0,w209,w3,w8,w2,w5],[w1,w0,w327,w3,w8,w2,w5],[w1,w0,w53,w3,w8,w5],[w1,w0,w53,w6,w7,w2,w5],[w1,w0,w97,w6,w7,w2,w5],[w1,w0,w212,w3,w8,w2,w5],[w1,w0,w119,w3,w7,w2,w5],[w1,w0,w149,w3,w8,w2,w5],[w1,w0,w120,w3,w8,w2,w5],[w1,w0,w216,w3,w7,w2,w5],[w1,w0,w217,w3,w7,w2,w5],[w1,w0,w121,w3,w8,w2,w5],[w1,w0,w72,w3,w8,w2,w5],[w1,w0,w17,w10,w3,w8,w5],[w1,w0,w17,w3,w8,w7,w5],[w1,w0,w17,w3,w8,w5],[w1,w0,w17,w6,w7,w2,w5],[w1,w0,w10,w6,w8,w2,w5],[w1,w0,w218,w3,w7,w2,w5],[w1,w0,w3,w353,w2,w5],[w1,w0,w3,w8,w359,w2,w5],[w1,w0,w3,w8,w103,w2,w5],[w1,w0,w3,w8,w363,w2,w5],[w1,w0,w3,w8,w74,w46,w5],[w1,w0,w3,w8,w74,w5],[w1,w0,w3,w8,w364,w2,w5],[w1,w0,w3,w8,w46,w2,w5],[w1,w0,w3,w8,w370,w2,w5],[w1,w0,w3,w8,w32,w2,w5],[w1,w0,w3,w8,w372,w2,w5],[w1,w0,w3,w7,w103,w2,w5],[w1,w0,w3,w361,w2,w5],[w1,w0,w3,w103,w2,w5],[w1,w0,w86,w8,w2,w5],[w1,w0,w102,w8,w2,w5],[w1,w0,w24,w6,w8,w5],[w1,w0,w6,w8,w46,w2,w5],[w1,w0,w6,w8,w32,w2,w5],[w1,w121,w3,w8,w2,w5],[w1,w10,w3,w8,w32,w2,w5],[w4,w0,w213,w10,w6,w2,w5],[w4,w214,w45,w3,w2,w5],[w39,w10,w6,w7,w2,w5],[w0,w82,w6,w7,w2,w5],[w0,w118,w6,w7,w2,w5],[w0,w337,w3,w54,w2,w5],[w0,w101,w10,w6,w7,w2,w5],[w0,w101,w6,w7,w2,w5],[w0,w120,w6,w7,w2,w5],[w0,w72,w6,w7,w2,w5],[w0,w17,w10,w6,w7,w2,w5],[w0,w17,w6,w7,w2,w5],[w0,w58,w6,w7,w2,w5],[w0,w45,w6,w7,w2,w5],[w0,w10,w24,w6,w7,w2,w5],[w0,w10,w6,w8,w7,w2,w5],[w0,w10,w6,w8,w2,w5],[w45,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 66) (nx := stop_x_5) (decHints stop_P 1906 [0x195fb01df0bfcfc0,0x3b0b9701dfe1f1b4,0xa5f1b30f1b4b91b2,0xfbb51b30f20f4b92,0x1df0b9906f1f3b20,0xb92d03b3b0b53bc0,0xbb0e31b1e25c4e20,0x931b4b4b5c4b5cbb,0xc4b3394b990e5c33,0x5e31b3302fe014f5,0xb4e9bab6e9b2e39b,0x5b30339ab35ab1b1,0x5abc1f31b690df34,0xc1fd0fc1f3b1bd0f,0x1f33003b003abc1f,0x1fab5c1fab500abc,0xf3b3b5690df735bc,0x5b535b3322ab030d,0x4b7555b5b5d8f5b2,0x75b9c4b23b332377,0x55c5b3b5b555b5b5,0x5b77bb75b7555b5b,0xbe0f50b0501e5c1e,0xe2bb23b2325c29c3,0xb221e34bbb31b990,0xf94b1b3b2bb4bbb4,0x5c57757bb35113f0,0xe4f3f0f335b5b35b,0x266f223f4b551b2f,0xf85f03b240f94b93,0x1b05330040f94b43,0x1b9cab0577abab77,0x495f09c54f2f156f,0x1294b43f533f03b2,0x90b3b090b3b08b5b,0x1b22bb4b710b50,0xb3b3b02f1b1b003b,0x663b3b61b1b3b3b1,0x8b502f54b01b05b1,0xbcbc8b9bbc02d0df,0x11232bc22bcbc244,0x44b2e40c0c1140e2,0xb0e21b444b444b3e,0x3e24b4b1b13f1e31,0xbd3f4b1b1b80f31b,0x90fa0f03b5c1b0e4,0x75f3b3bbb1b234f9,0x371b21e37111b80f,0xb1b4b2421b115757,0x3111e24b1b3b1b33,0x4b1b4b663b3b6223,0x3b50b501b3b1b1b5,0xf61b5a0df63b3b00,0x3b1b00304e1b4d12,0xb31b4b21b1e21b66,0xb21b0e4bd01df4b1,0x2e293b3b64f0e294,0xb3b890df9c990e3b,0x890df9c790df22fb,0x79c790dfbb0e3b22,0x555b5b50e25b335b,0xb23b23b1e3234b9c,0xb003b29c4b5b29c4,0x4b9c23b1e23b2113,0x3b9c4b4b0e3b5e0,0xbbb01fe1fd2f291b,0x31b551b4b5117755,0xc1b4b2421b334b1b,0x1c5b5b335b3115b1,0xc0e34ce4f391c1c3,0xb3e0bb11f13482f4,0x33b23b2250f32bb4,0xb3377443b3b44bbb,0x11f55bb4b5110e2b,0x250fbb21e34bbbbb,0x1c1bd1f4bbb4b4b2,0x4b0e2bb2e2f2e23b,0x2bb4b22114bbb33b,0xbb23b230e294fb6f,0x21e34bbb990e250f,0x2f88f1bbb4b3b3b2,0x34b0e256f0e25b2f,0xf9c1e4b9c35b5b00,0xe258bbb4b11f1a6,0xbbb35b4b0e2bb25b,0x2022c5fbb4b22004,0xbb9250fbb0e23b0e,0x377bb4b3b3b3e04b,0xb1e34bbb551125b3,0x3f265f221fbb4b23,0xdf01f224f80f94b0,0x22c2f2e24b939801,0x334bfc1b1b3901df,0xe235e24b4bfc4b22,0x30f24f03f1e31b37,0xb97e390e4b4c940f,0xb9921ba5f4c90e4,0x1b1b333b0e31b300,0x1b1b61b5a0df600,0xdbf671f71f68b8b0,0x3b90f4d960df0e4d,0x3b3b61b3b3b0e01e,0xe03b5b5b2e1b3b6,0x1b5b63b3b61b3b5b,0x2f90f46f35b2322e,0x50154b331e535441,0x66f3be3f23f50b3b,0x3b3b00e223f3b3b0,0x2550e066ab00923f,0x1b000e1bc4f34f2,0xc8f60e1b75f1e1b0,0xb090f9015b5b161b,0xab0abd14f7534f54,0xd0b622000e2340da,0x1c39c4f0b0bc4f60,0xf2944f5ab51cab99,0x8f1b1b44f04b9332,0x631b5b0e5335335c,0xc300373351c351b6,0xfab1cab1c1e0ab31,0xf286ff3fab0ab033,0x3b2284f594b02f03,0xfc0b03b15b502f9,0xbb54f50b050bfc0b,0xf03bbb0b9954f03b,0xb3b3b43f220b9954,0x45f1e045f9c3b3b1,0xf54b01c15b3b3b9c,0x3b64f54b15b43f88,0x21f50b174f0b903b,0xf3b84f221f65f86f,0xa6f50b196f0b9921,0x3b4bbb33bb6f50b,0x1b0b903bbbc5f0b9,0x1f6cd0fcbf96c53f,0x31f221b1b00751fb,0xbb6ccbfcbf42fcbf,0xb1f6cf1f41f1b1b,0x5b516cb1f6cb1f1e,0xf09bb1b2231f54b1,0xb3b50b0d8f4b9931,0x8bab68bab63e08b8,0xbc8f03b13f90bbb2,0xa01df2e202e2091,0xb0bfc0b0b3e00bfc,0xb903b3b20220fc0,0xe2003b050b99003b,0x1b0b63e00b1b01b0,0x8e1bc4fa0f1b0b6,0x201b1b6600030df0,0xbb4b4004bbb03b0e,0xb21b2e2021bbb4b4,0x1b4b61e04b1b01b4,0x392232352f1b4b6,0x9ab4c044f9322f3,0x2fab0e0bb04cab0e,0x2f261f2023b4cab8,0x4f324b90bb1b24fd,0x233114bbb33b1e29,0x3b61fbb4b43b3b42,0x339448f2bb41f23b,0xbdb11338380e363f,0xb3533883730e733d,0xf335b530e55c0e5b,0xbb7731b5b758d332,0x355bb4b51122334b,0xb4bbb4b4b1e2bb1e,0x750e7bb77bb775b5,0xbbb1c575571173b5,0xdf1e4dbc1ebb1cb,0xc6638b371f1b3396,0x14b9c5b23bb5f4db,0x3b25b330e4b9c721,0xb23b23b0e3255e0f,0x2233532e535119c4,0xf332255b0e55b74f,0x7bb722331154b284,0x7796f22337776f4b,0x104f4b2c5f335755,0xd5c5b1b1b54b5c75,0x71b1b1bb15c153fd,0xb3b3b99dd5c7bbbb,0x1fdd5c555cdd55b5,0xbb55111e5c42f5c5,0xb8b555b5c5b3b2e5,0x23e371150e5c5b58,0xb775c4b77bb75c1e,0x75b5c223393774b4,0xc575c4b25c335755,0x2fdd54b95b9595c1,0x3b5b3b3b5c57e4f5,0x2f1b0e254b951f3b,0xbbbb20f61ff0f1b3,0x1b991bbbdd5cbb5c,0xe5c42f5c53f0e3b,0x22dd5c5c52f9dd99,0x1e21e363f30e5cdd,0x74b4b75c4b7bb75c,0x2e4b5e25c27e31e1,92]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 170 = stop_d_6.length := by decide +kernel
def stop_d_7:=[[w61,w28,w1,w0,w3,w2,w5],[w61,w21,w1,w0,w3,w7,w2,w5],[w61,w1,w18,w0,w3,w7,w2,w5],[w61,w1,w0,w3,w8,w2,w5],[w107,w1,w0,w3,w8,w2,w5],[w156,w1,w0,w3,w8,w2,w5],[w55,w1,w0,w3,w8,w7,w2,w5],[w55,w1,w0,w3,w8,w2,w5],[w29,w20,w1,w0,w2,w5],[w29,w28,w1,w0,w3,w2,w5],[w29,w19,w1,w0,w3,w2,w5],[w29,w1,w140,w0,w3,w2,w5],[w29,w1,w64,w0,w3,w2,w5],[w29,w1,w321,w0,w3,w2,w5],[w29,w1,w0,w145,w3,w2,w5],[w29,w1,w0,w71,w3,w2,w5],[w29,w1,w0,w10,w3,w2,w5],[w29,w1,w0,w3,w8,w5],[w29,w1,w0,w54,w2,w5],[w29,w1,w0,w6,w2,w5],[w158,w1,w0,w7,w2,w5],[w129,w1,w4,w0,w3,w24,w2,w5],[w22,w59,w4,w0,w3,w2,w5],[w22,w12,w0,w10,w3,w2,w5],[w22,w4,w0,w17,w10,w3,w2,w5],[w22,w4,w0,w17,w3,w2,w5],[w22,w4,w0,w58,w3,w2,w5],[w244,w1,w0,w3,w2,w5],[w20,w28,w1,w0,w7,w2,w5],[w20,w28,w1,w7,w2,w5],[w20,w16,w1,w0,w7,w2,w5],[w20,w1,w64,w7,w2,w5],[w20,w1,w0,w10,w7,w2,w5],[w20,w1,w0,w8,w7,w2,w5],[w20,w1,w0,w8,w2,w5],[w247,w12,w1,w0,w2,w5],[w162,w1,w4,w0,w17,w3,w2,w5],[w41,w1,w4,w0,w17,w3,w2,w5],[w41,w1,w0,w10,w7,w2,w5],[w41,w1,w0,w7,w2,w5],[w41,w4,w0,w10,w6,w2,w5],[w33,w4,w0,w10,w6,w2,w5],[w168,w1,w0,w3,w7,w2,w5],[w59,w1,w4,w0,w17,w3,w5],[w59,w1,w0,w3,w7,w2,w5],[w59,w4,w0,w3,w6,w2,w5],[w27,w1,w0,w3,w8,w2,w5],[w27,w0,w6,w7,w2,w5],[w172,w12,w1,w0,w3,w2,w5],[w172,w1,w0,w3,w54,w2,w5],[w258,w1,w4,w0,w3,w2,w5],[w259,w1,w4,w0,w3,w2,w5],[w133,w1,w4,w0,w3,w24,w2,w5],[w133,w1,w4,w0,w3,w2,w5],[w260,w1,w4,w0,w3,w2,w5],[w31,w12,w1,w0,w3,w2,w5],[w31,w19,w1,w4,w3,w2,w5],[w31,w1,w4,w0,w97,w3,w2,w5],[w31,w1,w4,w0,w3,w24,w2,w5],[w31,w1,w4,w10,w3,w2,w5],[w31,w1,w0,w6,w7,w2,w5],[w31,w4,w10,w3,w6,w2,w5],[w134,w1,w4,w0,w3,w6,w2,w5],[w134,w1,w4,w0,w3,w2,w5],[w77,w1,w0,w3,w8,w2,w5],[w77,w1,w0,w3,w7,w2,w5],[w28,w38,w1,w0,w3,w2,w5],[w28,w1,w0,w53,w3,w7,w2,w5],[w28,w1,w0,w3,w8,w2,w5],[w28,w1,w0,w6,w7,w2,w5],[w135,w1,w0,w3,w7,w2,w5],[w173,w1,w0,w3,w7,w2,w5],[w21,w38,w1,w0,w3,w7,w2,w5],[w21,w1,w4,w0,w82,w3,w5],[w21,w1,w4,w0,w17,w3,w5],[w21,w1,w4,w0,w3,w24,w5],[w21,w1,w0,w6,w7,w2,w5],[w108,w1,w0,w3,w7,w2,w5],[w174,w1,w0,w71,w3,w2,w5],[w266,w1,w0,w3,w2,w5],[w267,w1,w0,w3,w2,w5],[w268,w1,w0,w3,w2,w5],[w270,w1,w0,w3,w2,w5],[w12,w19,w1,w71,w3,w2,w5],[w12,w180,w1,w0,w3,w2,w5],[w12,w185,w0,w10,w3,w2,w5],[w12,w287,w0,w3,w2,w5],[w12,w1,w140,w10,w3,w2,w5],[w12,w1,w298,w0,w10,w3,w2,w5],[w12,w1,w308,w3,w2,w5],[w12,w1,w314,w0,w3,w2,w5],[w12,w1,w0,w145,w3,w2,w5],[w12,w1,w0,w98,w3,w2,w5],[w12,w1,w0,w331,w3,w2,w5],[w12,w1,w0,w211,w3,w2,w5],[w12,w1,w0,w71,w10,w3,w2,w5],[w12,w1,w0,w82,w3,w5],[w12,w1,w0,w334,w3,w2,w5],[w12,w1,w0,w10,w339,w3,w2,w5],[w12,w1,w0,w228,w2,w5],[w12,w1,w211,w3,w2,w5],[w12,w1,w71,w10,w3,w2,w5],[w12,w296,w0,w3,w2,w5],[w12,w114,w0,w10,w3,w2,w5],[w12,w0,w10,w3,w6,w2,w5],[w19,w16,w0,w3,w7,w2,w5],[w19,w26,w0,w3,w7,w2,w5],[w19,w1,w4,w0,w3,w24,w2,w5],[w19,w1,w4,w100,w3,w2,w5],[w19,w1,w0,w3,w54,w2,w5],[w19,w1,w0,w3,w8,w7,w2,w5],[w19,w1,w0,w3,w8,w2,w5],[w19,w1,w0,w6,w7,w2,w5],[w19,w4,w45,w3,w2,w5],[w109,w1,w202,w3,w2,w5],[w109,w1,w3,w7,w2,w5],[w278,w1,w4,w0,w3,w2,w5],[w281,w1,w4,w0,w3,w2,w5],[w67,w1,w0,w3,w8,w2,w5],[w67,w1,w0,w3,w7,w2,w5],[w68,w1,w18,w0,w3,w7,w2,w5],[w68,w1,w0,w3,w8,w2,w5],[w68,w0,w6,w7,w2,w5],[w78,w16,w4,w0,w3,w2,w5],[w16,w50,w0,w3,w7,w2,w5],[w16,w1,w57,w4,w0,w3,w5],[w16,w1,w4,w0,w17,w3,w5],[w16,w1,w4,w0,w3,w24,w5],[w16,w1,w201,w0,w3,w2,w5],[w16,w1,w96,w0,w3,w2,w5],[w16,w1,w64,w0,w3,w7,w2,w5],[w16,w1,w0,w6,w7,w2,w5],[w16,w4,w0,w3,w226,w2,w5],[w16,w4,w0,w3,w102,w2,w5],[w16,w4,w0,w3,w24,w6,w5],[w16,w0,w6,w7,w2,w5],[w44,w1,w0,w3,w7,w2,w5],[w182,w4,w0,w10,w3,w2,w5],[w182,w4,w0,w3,w2,w5],[w183,w1,w0,w3,w7,w2,w5],[w285,w1,w0,w3,w2,w5],[w50,w1,w0,w3,w8,w2,w5],[w112,w1,w0,w3,w8,w2,w5],[w38,w1,w18,w0,w3,w7,w2,w5],[w38,w1,w0,w3,w8,w2,w5],[w38,w0,w6,w7,w2,w5],[w187,w1,w0,w3,w7,w2,w5],[w26,w1,w0,w3,w8,w5],[w26,w0,w6,w7,w2,w5],[w1,w113,w0,w7,w2,w5],[w1,w94,w0,w3,w7,w2,w5],[w1,w94,w0,w3,w2,w5],[w1,w95,w0,w3,w7,w2,w5],[w1,w57,w4,w0,w3,w6,w2,w5],[w1,w57,w0,w3,w7,w2,w5],[w1,w195,w0,w3,w7,w2,w5],[w1,w4,w142,w10,w3,w2,w5],[w1,w4,w203,w0,w3,w24,w2,w5],[w1,w4,w39,w0,w3,w24,w2,w5],[w1,w4,w39,w10,w3,w2,w5],[w1,w4,w0,w97,w3,w6,w2,w5],[w1,w4,w0,w97,w3,w2,w5],[w1,w4,w0,w328,w3,w2,w5],[w1,w4,w0,w210,w98,w3,w2,w5],[w1,w4,w0,w210,w3,w2,w5],[w1,w4,w0,w329,w3,w2,w5],[w1,w4,w0,w213,w10,w3,w2,w5],[w1,w4,w0,w336,w3,w2,w5],[w1,w4,w0,w17,w3,w6,w2,w5],[w1,w4,w0,w17,w3,w9,w2,w5],[w1,w4,w0,w17,w3,w368,w2,w5],[w1,w4,w0,w17,w3,w106,w2,w5],[w1,w4,w0,w10,w3,w24,w2,w5],[w1,w4,w0,w10,w3,w232,w2,w5],[w1,w4,w0,w3,w350,w2,w5],[w1,w4,w0,w3,w351,w2,w5],[w1,w4,w0,w3,w24,w154,w2,w5],[w1,w4,w0,w3,w358,w5],[w1,w4,w0,w3,w232,w2,w5],[w1,w4,w0,w3,w367,w2,w5],[w1,w4,w0,w3,w154,w2,w5],[w1,w4,w100,w10,w3,w2,w5],[w1,w305,w0,w3,w2,w5],[w1,w309,w0,w3,w2,w5],[w1,w201,w0,w3,w2,w5],[w1,w96,w0,w10,w3,w2,w5],[w1,w202,w0,w3,w2,w5],[w1,w311,w0,w3,w2,w5],[w1,w317,w0,w3,w54,w2,w5],[w1,w39,w0,w6,w7,w2,w5],[w1,w39,w0,w7,w2,w5],[w1,w116,w0,w3,w8,w2,w5],[w1,w64,w0,w3,w8,w2,w5],[w1,w64,w0,w6,w7,w2,w5],[w1,w205,w0,w3,w7,w2,w5],[w1,w18,w0,w3,w7,w104,w2,w5],[w1,w18,w0,w6,w7,w2,w5],[w1,w0,w209,w3,w7,w2,w5],[w1,w0,w53,w3,w7,w2,w5],[w1,w0,w145,w3,w7,w2,w5],[w1,w0,w82,w3,w7,w2,w5],[w1,w0,w118,w3,w7,w2,w5],[w1,w0,w101,w10,w3,w7,w2,w5],[w1,w0,w101,w3,w7,w2,w5],[w1,w0,w120,w3,w7,w2,w5],[w1,w0,w72,w3,w7,w2,w5],[w1,w0,w17,w10,w3,w7,w2,w5],[w1,w0,w17,w3,w7,w2,w5],[w1,w0,w58,w3,w7,w2,w5],[w1,w0,w45,w3,w7,w2,w5],[w1,w0,w10,w3,w54,w2,w5],[w1,w0,w10,w3,w8,w7,w2,w5],[w1,w0,w10,w3,w8,w2,w5],[w1,w0,w10,w6,w7,w2,w5],[w1,w0,w343,w3,w2,w5],[w1,w0,w344,w3,w2,w5],[w1,w0,w3,w8,w7,w46,w2,w5],[w1,w0,w3,w8,w7,w32,w2,w5],[w1,w0,w3,w8,w46,w2,w5],[w1,w0,w3,w8,w104,w2,w5],[w1,w0,w3,w8,w32,w2,w5],[w1,w0,w3,w8,w75,w2,w5],[w1,w0,w3,w7,w360,w2,w5],[w1,w0,w3,w7,w152,w2,w5],[w1,w0,w3,w7,w74,w2,w5],[w1,w0,w3,w7,w74,w5],[w1,w0,w3,w7,w46,w2,w5],[w1,w0,w3,w7,w369,w2,w5],[w1,w0,w3,w7,w32,w2,w5],[w1,w0,w3,w362,w2,w5],[w1,w0,w86,w7,w2,w5],[w1,w0,w221,w7,w2,w5],[w1,w0,w102,w7,w2,w5],[w1,w0,w24,w6,w7,w2,w5],[w1,w0,w230,w7,w2,w5],[w1,w0,w6,w8,w7,w2,w5],[w1,w0,w6,w8,w2,w5],[w1,w45,w3,w7,w2,w5],[w4,w39,w10,w3,w6,w2,w5],[w4,w0,w82,w3,w6,w2,w5],[w4,w0,w118,w3,w6,w2,w5],[w4,w0,w17,w10,w3,w6,w2,w5],[w4,w0,w17,w3,w6,w2,w5],[w4,w0,w58,w3,w6,w2,w5],[w4,w0,w45,w3,w6,w2,w5],[w4,w0,w10,w3,w24,w6,w2,w5],[w4,w45,w3,w6,w2,w5],[w0,w10,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 170) (nx := stop_x_6) (decHints stop_P 9316 [0x25044f0e050208c0,0x8c0b4e3f8c8c3e02,0xf1e0b8c0e08c2044,0xc71f01c701b0df0d,0x36f508cf0bb0b08,0x1b057f020bb0bd1f,0xe0791df0090df00,0xf2e200b00b0bb009,0x3e00bbb8c8c0be0d,0xaf0e2bb0b44bb0b4,0x9320090df0221b21,0xb2bb0e29002fcf2,0xf4b2bb1e23b2e292,0x14bbbf3f04f33e0d,0xbb4b44bb4b422331,0x991df0e03b02020,0x1b0e200b00b01b09,0x61b0b63e00b1b770,0xb0b93b003b71b0b6,0x59f2e1f58d0e3b53,0x1df1b3b000e3b21b,0xb1b0b991b1b990a9,0xfc4ff1f1b20f9ed0,0x3b3b1b1b3b1b1b30,0x1b8b8b3e1b3b1b1b,0x661bc8f61be1fc4f,0x64e01b00fe01b1b,0x991b9e35e092e030,0x99ab0e90eab1b91b,0xe03b0e050201b01b,0x9ac901b4e01e2550,0x1b2090bac2e0bac9,0xf1b20ac1e0bac0e0,0x60e21b231e2020b6,0x1b30030931b0e21b,0x2e21b290b0b91b99,0x3f4b0e1b31b4b21b,0xe21b29b21b0e4bd,0x2b9b7e260e29b22b,0xb9b09902b002b09,0xb0e9b1e2b1b2e0b9,0x1e071b09b0e0b9b0,0x1b00201e260e03b,0x1b1e0b1b991b1e09,0xb01b01b0b0b1b1e0,0x203e260e01b2e01,0x1b1b991b2e0901b0,0xe1b1e01b2e0b90b,0x201b0e0bce0df0b,0xb0e0ac0e01b01b0e,0xc1e01b00203e2ac0,0x901b0b0bac0b0ea,0xe0b90bacac99ac2e,0xb22b29b28b0e2ac3,0x9b2b1b7e288b0e29,0x2b092b9b0e0b0e,0xb3e0b90b9b09902b,0xe26c23220201e29,0xe240f321b21b0e26,0x4b6c4b6cbbbb31b1,0x996c300309393f4b,0xb90b0b4b0b996c6c,0xe23e096e022e06c4,0x1e07e0df06e22e01,0xbfb0b3be1ff0f3b,0xb0b3b0b0b3b5e01e,0xe01e20b4e09bae0f,0x9b999b1e01b06e22,0xb2e0b5e01e0b9b0b,0xf2244e04c00fe09,0x92e24c2e20200e24,0xb4c94c994c1e01b0,0x4c994b997e090e4,0x35339e015e050030,0xe052e31b2e31e00e,0x551e062e01b07e51,0xdfab404702b0e5ab,0xdf673f14f02f6601,0x54422aa5b45b44a0,0xe45b5b0e45b445b5,0x20c14d18b1124474,0xb2e41140e211231e,0x1f7f0e44b2e49944,0xe484c0f45b46b0e4,0x2e4fd5d5d22447c0,0xb55c0f470e414141,0xa54668b3e4c0f445,0xe4111e455226644a,0x4e07afde03e40e50,0x323232321e032326,0x51e052e0507e51e0,0x31a0df700e5ab5,0x1b79705001e31e05,0x50502e31e5ab575,0xe5490df5575750e,0x34f005ab0501b5ab,0x80f71b70501e3de0,0x31e0490df57abab5,0xf50eab51e052e05e,0x15b31b2e3030490d,0x8c50e30035775391,0xb33931b3551b0eab,0x1b1b3830e1b0e31,0x505e31e01e306fe,0xb551e062e01b05e5,0x110f735351e30e5a,0xdf0e571e35350e31,0xe57971b300355cf0,0x351b6631b5ab571,0xe3002e391f7e03b0,0xb01b001b01b75750,0x551b1eab50e09ab1,0x1bab0ab090e0900,0xb01b00e931b069f3,0xb31b390ab01b0901,0x1b3393312f322f31,0x1b91b992e1b93ab3,0xdfab690e091babab,0xb991b9961b9ab5a0,0x2b030302b002b001,0x32b02b02b02b02b0,0xe09b2e2b332b2b3,0xb30c32f0df9b4e2b,0xf6e9b39b39b39b31,0xf4c0f5b5844e9bd4,0x408498fab5d03c2,0x98f7301ff2f5b45,0x3115535351e35ab5,0xfe4f7c1f7335350e,0xc1f5b01f300377b8,0xabab5b5bb8f55b5b,0x300b8fe4f353d2f5,0x5e31e01e3be055e0,0x5ab55b8f575751e0,0xeab51e052e0e2f0,0x3435b311a322b8f5,0x7690df71e3530c0e,0xaaf2f3377590df1d,0x90df1d33aa590df5,0x6a1df2e340f23235,0x30c0e37c40e35311,0x2f7c47c440e35334,0x2f940e7c33eb384a,0xff0df57c7c51e34a,0x5b535b0e0330e25b,0xb0b5b5ccf5b95b2,0x5b1e211f32555b5b,0x4b23b23b23774b73,0xa7aa04a4a0d0ea9c,0xbcb1d7747440e5ba,0x5b555b0e05b570e5,0xb0b0b5b56c5b3b00,0xe5b50f0e5b7555b5,0x46c6c0d5b77bb770,0x1ea50ea4a226c6c4,0x50f5b0d540ea7ca5,0x7744a7447c0d5b5b,0x27c1d1ea447c5ba4,0x9320f91df0226c0e,0xb22bb2923b2dcf2,0x3f321b0e29922ed,0x2233114bbb31b1e2,0x11ec11bb4b6bb4b6,0xc54e1caf2e122e13,0xdf575751e21e3533,0xf27e31e154b552c0,0x2c0df50e4b55e203,0xc0c122b2b92b9b2,0x48b449b2b002b001,0xe2b33449b0e0b71f,0xf0df9b0e2b1e09b0,0x329b9bd4f0e9b003,0x99b999b071f3e023,0xe03999b0bab0bab,0x9b00ab0e9b0e071f,0xa19b9b09b09b09b0,0x645b50054402201a,0x4e45b5b66446b45b,0x5b61e47e01331447,0x4004040e066446b4,0xf71c4abc9f64470e,0x1aa18f0dfcca8f02,0xb76cc75005770220,0xcc1ccc1c776670e6,0x4477e01331cccc77,0x2b0e06670e6b76cc,0x2b2b2ccab77002b0,0x4cc2b002b0019912,0x44cc0e0bd4f4cc4,0xcc000c0c52b2b51e,0xdb6441133ccccd4f,0xc0e3a3003a3a665,0x5abcca8f77451d53,0xab5704abc9f46447,0x76440100113a1ab5,0x30a530c2e3a3467,0x53531135c0df1daa,0x9cf991c1e0505001,0x3f733c51c0e4bab5,0xe05531c30e00e31,0xfab05065f1e0ab1c,0x7c4770e43511201d,0x3a3a530c0e313f33,0xdf1d0e35b35b33aa,0x18d524f6b46a15c0,0x76006600602201aa,0xcc66b58d5665cc00,0x55cc4e5cccc1e5cc,0xdf3b23b861df258d,0x3b3b091f03b3ba91,0xb3b3b2afac0e3b9,0xf3b3b23f993b3bed,0xb3b3b1b3bac90ff3,0x3bac2e3b45f9c3b1,0x7715b5b19cac1b0e,0x75ac73b75570e075,0x78c3b71c55770b0b,0x9cac1b3bac3b3b4e,0x30022e6f23b22525,0x43b3b409f3b3b010,0xf220b3f0250e2004,0xc0303b200250e275,0x71b1b88f99c1e4b9,0x3b50b0580fac45f7,0x1f03b3b0023b0cf2,0x53b53b53b93b3b09,0xb2afac3b3b990e3b,0x33f993b3bed0b3b3,0xb53b501b03b1e23b,0x3b53e09c45f9c9c3,0x11f2721129cac53b,0x991c055cf01c4e01,0x2273c51c1e4b53af,0xe0505521c20e020,0x3f1e0b3f000e4b1c,0x5b5b1301df4b0503,0xac0070e500550051,0xb4e5d1f3b585f1e5,0xe0122158d55ac3b8,0xb750af7971e05074,0xe0702202255770b0,0xb00b095f00770b73,0x3b3b0171b1bf0df0,0x7121f58d56dbb0b0,0x4743361016442214,0x474464644774770e,0xe76a04644877aa74,0xaa89d774676445,0xbababdb60e060044,0x14f6db6441c8cdbd,0xb75b1172cc3fdbdb,0x1b0e01b1c99150f5,0x1c0e537f001c1b1c,0x21f55773c51c0e4b,0x1c1c9592e51c4c1c,0x4c444c4c1e1c8b6d,0x1b5055015b5b14c,0x53b001b071b0e50e,0x7e5a0f1e50b51b0e,0x61b3b31f1b3b558b,0x9b288b2e20e51b56,0xb1e288b0e29b222b,0xb39b0e0b0e9b0e22,0x9b0b40b449b11332,0xe293e21e02e20022,0x930036e21e02e262,0x3031e0b90bdb9db,0x20209e292e0b0303,0xb1e2bde264e28b0e,0x8b0b8b8b88b88b88,0x7e288b0e0b8b5e2b,0xbde262e28b3e2020,0x1e0b80bdb8db81e2,0x2003e282e0b5e2b,0x2002e262e293e21e,0xb79792b2b0092b6e,0x2b02b02b70b0b790,0x8b3e28292e0b02b0,0xe2888b0e28b220c,0xdf8b282111e82b2b,0x18844b448440c3a0,0xe20d229b3e2189b2,0x9122129b1f0df9b0,0x41f40b0b41441900,0x9b4b1e9b29b220c2,0x22bc0e2bcbc2120e,0x5f18b0e140e21123,0x44b2e41e132f0c1a,0x2e28221e10e44b3e,0x2bde164e20e10e23,0x34343440b5e42b33,0xb220c2280e23e434,0x20c8b28b12160e28,0xe82b2b48448440e,0x29bbcbc888b4b88b,0x14b9bbc4b42128b1,0x20e10e232e28221e,0xb5e42b332bde164e,0x1223e43434343440,0x8b260e28b229b212,0x419009211220c8b2,0x8840b0b4b0b44814,0x1b3e21b2e21e89b,0x212122ac0b0e21e,0xbac0b0eac02b01b0,0xc2b2b02b02b1b0b0,0xb41e0b44acac44a,0x3e140e21e03e2ac,0xe42b002b44b2e41e,0x21213e20e40b44b5,0x2225f0b0e21c222b,0x25f2b2b0e22b2121,0xb002b0b0b25f0b0e,0xb41e0b4425f14412,0xe211235e21225f0,0x42b332b0e12b5e14,0xe42b002b40b40b5e,0x89b28bc0e40b40b5,0x3f12214bbc41f182,0x20e12110b84b40c9,0x2e147e232202e11e,0xc3381e44e10c3e18,0x3435e433444b1e40,0xe45e140e211233e2,0xb44b5e4900944b2,0x41f0f0df9b2bc0e4,0x4b40c93f4b9b2bc2,0xe021e01e29b223e1,0x1001e132f1144e20,0x5e42b002b42e143e,0xe402b4044040444b,0xe10e233e20e12113,0x32b8e12b3e144e20,0x434343440b5e42b3,0xbc0e282bc1e23e43,0x1de0df80e21c220c,0xbc1211220c82bc12,0xc2b2b44b44bc440c,0x9e2bc4b84b9b80eb,0x2bde264e28b2e22b,0xb8b8b88b88b88b1e,0x88b0e0b8b5e2b8b0,0x40e21120cbc3e211,0xc8b1e28b0e2ee0df,0xbc44bbc4bc441120,0xc0cbc4b44b9b40e,0x4110c0c40f3230e2,0x40c8b0c8b1140c0c,0xc993f4a2f7c47c4,0xa2f940e7c98b8989,0xc7c0c0c440c7c114,0xb35b115b5b95b5b7,0xb4b5b5b90e5b1b35,0x55b5b5115b5b75b5,0x111b1bd3f2e1b5b5,0x31b0e10e1b441b1b,0x74f714b4b991b21e,0xe1b31b50e15b2e1,0x5f1b2114b4bd3f4b,0x3cf602b1b4b2422b,0x6b446db3a1a9f496,0x85001e32b35351d6,0x80e3db353db31155,0x4d586db665663553,0xf34d0e00e3003223,0x290b0b9dbf994dfb,0x760df4d3dbf3324d,0xd224d4d4f0df0e4d,0x3b4ddbf661134d34,0x3b003b3b5c91df50,0xb254bd3f58c21cf9,0x1b01b093b1b226c1,0x1be91dfecf1b3b3b,0x1b0e91b1b79f3b1b,0xb21b290b0b92cf1b,0x1b2b5f1b2c4f76f1,0x1b1bd3f2e1b64f2e,0xb1b61bc8f6223311,0x23003053511ec151,0x517f59599f250e02,0x5515b12130e1511e,0x55af0df0e5bb3353,0x81154b24276f3311,0x6b4844db71e373e1,0x2e185e174f3e146b,0xe6b684744873374,0x46b4436b34343764,0x231e2de1be64e184,0xe635352e263e28b2,0x2e21e3531e10e683,0x2d3f25e303fe18e5,0x3a0e54b551e262e,0x6966a60061001022,0xe3a3a1e3a336a6b,0x3a99dbdb99db939,0xba60e30036a46022,0x78386e3a366aa6b6,0xb3b4af3bfcf3b887,0xb3b3b2e23b003b1,0x53f3bc5f993b3bed,0x2f3b223b23b23b3b,0xe3b221e35f0df9c1,0xb7525b9cdb0dfbb0,0xb5b50e25b300355,0x3e251f32555b5b0b,0xb23b23b234b9c35b,0x2f15b8b525b259c4,0x93223b23b009c0b4,0x23b213b1213b2020,0xf0223b23b0e23b0e,0x9c33b0e213b12052,0x29c4b4b0e3b3e04b,0x251f2014e0211f1e,0xdf1c42f5e01e252e,0x1e4b7c0df4b1c790,0x4b1e04b2e052fee0,0x11330a0307c0df2e,0xea3300a7a33a2e3,0xdb1ddb1d30c2e355,0x11771bb050df1ddb,0x194f315b1551b4b5,0xb114b1b31b14b191,0xa16061aa1b4b2421,0x41a166aa64a6aa64,0x5b484428284a4aa4,0x1aa4a40eadb0e45b,0x4a4a41a1a4aa1a04,0x3a41ddb2e45b5b22,0xb4a10e01a003a400,0x20e3a31a133a3aaa,0xdb62e2a41ddb4432,0xa0b0ba6225a2ba6a,0x8322a22a22aa266a,0x1e21a88dbdb240e2,0xb0ba611533a6adb6,0xa11a11aa12166aa0,0x588dbdb240e28321,0xb315b63f50b55bbb,0x2002300355bbb515,0x3c55b5b4b4b5b511,0xb0e12121315b15b1,0x4bbb31b5b15b0e15,0xb7bb4b242bb1e311,0x86e3665b5b633435,0xb340e31e81135b83,0x6644611434374886,0xdb3db4142e194f31,0x40e3433434116b43,0x30ea311a3adb446b,0xbdb3db43223361f3,0xe32c1d34340e35bd,0xf5bdafbb5bc3f1d0,0xf5beb5b3355bbb50,0xb55b0e107fbb2251,0x1b1c3c54c95b82f4,0x94c1c2263f1c1b33,0x23982f4b4b4c91c9,0x34c934c9361f4c11,0x94c2924c4c382f4b,0x104c994c99424b24,0x202bb3003577501,0x155bb0e0b4b51120,0x5f235e0df3e1d6f3,0xb233114bbbbbc6f7,0x4bbb4b4b2422a4fb,0x1151e1333e19f0df,0x6744853356611618,0x355e166b66b66b1e,0xe153e11e6844db53,0xb3e63435ce62e185,0x230031e51e10e66,0x1e11e50b54b51120,0x254b2621b111e535,0xb00e9b2288b29b9b,0x8b8b8189b46f09b9,0x8b8288268b8868b0,0x88b28828820c20c2,0xb88b88b88b80e8b2,0x88b2e88b88b8b888,0x1b0e288b0e88b8b8,0x8af293200a1df022,0x1b2920b21b2923b2,0x14b1b31b4b21b5e2,0x21b4b61b4b622331,0x6f1b224a1df67f1e,0xb23b2932091f0228,0x329922ed0b22a4fb,0x3b1e2f8f3b0e2d5f,0x2233114bbb3be8f3,0x1bcf1bb4b443b3b4,0xf119f58dc6f958b5,0x277f200bb0b3b0e5,0x3b22932091f0221b,0x2a4fbb229223b229,0xb220f6f0299220b2,0xbb3b8c33b1e2f5f3,0xbb4b443b3b43e04b,0x100100e1fa1df11,0xe5f5e052e1d6f2e1,0x4b6c0df4b21fbbbb,0xf2e4b5e0f6fce01e,0x3003577502206c0d,0xf3253b0b5100125b,0x34bbb3b233b3e207,0x209e2bb4b2423b2,0xe2b5f9e202d7f1e2,0x4b2e239f3e249f30,0xf29f1e32e0df30e2,0x90e4bfb990f30f06,0xdf0e1fb90e4b95e3,0x1122e133e1faf3b1,0xe21e31b33c54e14c,0x190e4b4c94c994c1,0x43e249f4c227e31e,0xe30e04c994b991e2,0x31300135be300352,0x53c0df575753006e,0x3303069f350c0df5,0x5ab0c0dfab560306,0x310014e20203c0df,0x6f3b93b255350e03,0xe522532e50b53b59,0x54b252523b23b232,0x299f3252525b25b2,0xe52252525b25b253,0xf3b5503101e0df30,0xd565a6f84f3b1b79,0x5353ce5335560e58,0x25b5b20e58d55353,0x15b25b0e2e6f2e,0x20525b535b0e0331,0xb5b55b95b761df20,0xcf230e4b8c35b50,0x20aa1ef0df4b24b2,0x50d17f46b8009051,0xf5b15b1573f64a9f,0x5110e51b15b5b517,0x79f3b1b0e50e01b,0xe50b51b0e53b001b,0xf1b1cf558b2e51b4,0x5b0e51b5661b1b2c,0x15b1b5b1b5b5b70e,0x5b555b0e05b5175b,0x51155b005b089f3b,0xd5b2e1b5b50b5b5,0x3366111b1b441b1b,0x640e6430e682e366,0x3968673f0e688006,0xf6b9f4abdb7501df,0xd9fdb394a0df673,0xb056dbab4db47646,0xf9f1e30e6161ab6a,0x6640e6430e680e3,0x69cf1a686635a60,0x1a8fccccc9f46b50,0xb0dfcb0df2020a1a,0xa8fcc7706061eccc,0xcc0e6ba8f6776006,0xb6e03131331ecc66,0x7ccab77cc1e02b02,0xb76b667766cc1e07,0x446b1e40ccab66b6,0x2020446161c0f45b,0x4604062e41c5d5d,0x645b6006c0f470e4,0x61614466446b4c0f,0x6061e45520201e4,0x64464004600650e4,0x6048f16126a1df44,0x20663a331e6ed96b,0x696610106680e320,0x6b6a1e6a4a830036,0x8051a7fa44a1686,0xf73f7f4c0f446b90,0x3c0f46ab5004fe0d,0x9bd73f7fbdab505d,0x944673aac0f45ab,0x731d66bab40ea8a8,0xbbd0ea4a405dbd76,0xe00e3131301d66ba,0x65e07746462b02b6,0x198fab665b0e6b5b,0x7476764044e0313,0x4ab4466446b4765e,0x604db7b9f1cf7f34,0xf0dfab404bd6f0df,0x1e61e31e01e61e07,0x7e61e062e02bce0,0xe00e31310e68665e,0xabbd0e76762b02b7,0xab66bd0e6bab65e0,0x202033a3a3a3bd1e,0x3030e56a6530c3,0x171db751d65a6011,0xd1c20200e71c7a1a,0x7bd77bd1e7f7f1cb,0xb667066070404747,0x37131bdbd66b6b76,0x10530c2e370e35,0x8f03076746764371,0x1e048f48f5795774,0x2e02ce05e21e01e2,0xe60b665e07e61e02,0x2b28b28b28b28b20,0xb3e8b28b282820d2,0xe8b68b0e28b02b02,0x82b88e8b2b2b8b62,0xb88b8b2b8b2b8b2b,0x28b2202008fe20e8,0xb3e61e5be61e262e,0x2e1a6160e1210e60,0xdf0e6db112628b32,0x1e6a8a8a33566101,0x202208fe16860b6a,0x5be62e263e28b220,0x4e2000e60b3e6353,0xe24cf221e0be21e0,0x3037e530031e262,0x71f320e50b550303,0x71f3e00e32ba1df,0xf2e090b0b99b999b,0xb09b1b00ab0e9b71,0xeb5319b9b0608b09,0x30e00e3baf533131,0x51c5952e0500531c,0xe53e054b0e53c5,0xd50055001b0d9f1e,0x5eb535ab050e9f08,0xe535f9f530e53eb,0x531b1b31b1b33003,0x5b3f500550e05535,0xb01b01b1b8e5008e,0xf20e51b556050651,0xb1b29f3b27f3b25a,0x31f1b1e3b003b1b3,0x3b993b3bed0b3b3b,0x8b8b1b1b0e3b1b1b,0xb1b663b3b61b0e3b,0x223b16f3b26af21,0xb91e3b03b093b3b0,0x31f1b3b3b90e3b73,0x71b01b03b93b0b3b,0xb3b63e01b1b73b3b,0x1ea1df5211b1b663,0x5263f20e0225212,0x5a0f595052e05050,0x5016f1e02e51e02e,0x3b37f5b15b154b0,0x5775003b0553b077,0xb771b3b53b0b5500,0x1b1b83b1b0e3b1b1,0x947ffdfc0b43f005,0x51512b1df55b18d5,0x2e54c4c42fe5f2e,0xe51c585f00524f0,0x8b1e590e53c0e54b,0xe154c444c4c8d58b,0xf0b7bb73e0700103,0x77cf6e0500e74c0d,0x7f0050b0b7755779,0xb15b14c0df0b0405,0xce3f09f9e0df3af5,0xfac771e1b05058c8,0x7500ac051b500545,0x88f55ac0e0b45f57,0x1bac3b2afac3b88f,0x220212122acac1b,0xb77ac0e071e070e,0xac3e072e0500e7ac,0xc0050b0b77557755,0x32e11b1ac0b00b0a,0x7731b5b5751e1caf,0xb511200230034bbb,0x2bb331155bb0e0b4,0xb5b74bbb4b4b241e,0xaf7bb975b15b7175,0x7bb77bb775b5b77d,0x517003b50070550e,0xb1c750b0b7755715,0xdfca1dfbbbb44bbb,0x4b9c5b233b150001,0x101e2da1df322020,0x33b0e4b9c7233b10,0x6f3b93b25b300305,0xb23b23b2353b0b56,0xe2ea1df3252529c4,0x30532e53510101,0x55b95b481df20023,0x2626af2350b55b1e,0xfa1df3110101154b,0xb722334e0df371e1,0x30530e71c0df4b7b,0x557797acf2002300,0xb24277f1150b0b77,0x7510b1df1b1c0df4,0xc5b5b01f5d54b96c,0xf51511b1b87fb1f6,0xb5b5d5d1b1df5da7,0xb71b1b1bb516c155,0x3b5005b1f6c7bbb,0xc0e0bb1f55b5b3b0,0xc26f6c97ffd5d556,0xf55b1e56c6c446c6,0x55b6c5b19f552b1d,0xb5001e5bb551510e,0x8b2e55b116c5b003,0x74f72e156c666c6c,0x371e13b1df3173e1,0x77bb76c1e22e315f,0x3053774b4b776c4b,0x5575b556c2002300,0x4b2426c1150b0b77,0xc221e34d34d2326c,0xfb0df35fbc35fbcb,0xf9935f30033003bc,0xbfb0df0b9935f35,0x66113bc393f229ab,0xb6c575b1df35f35f,0xb003b5be0f5b3b03,0x21b2254b0b9997f3,0x1bfeaf1bfb7f0e1b,0xf5a1df1b1b1e21bf,0xbb1f6cbb6cbbbb20,0xbe2f0d2f093b1bfb,0x6c87f3bd0f9af3b3,0xb996c6c996c926f,0xf62233119ed0bb1f,0x15152e16c6c66cb1,0x515b15b15b121213,0xb1cbbbb33f9f3511,0x30eb35b4b4b55f4,0x5b5b95ba7f200230,0x331154b4b5b5b3c5,0x6e255f4b242b7f,0x21e028e6006008e2,0x605052e263e28b2,0xe1006e10e60b6606,0xb221e028e6006008,0x60605051e262e28,0x123b3b5b20e60b66,0xb3b20203b03bfc4b,0x3b2dabf500e3b73,0xb0dfaaf0b9f0f03b,0xffc20e3b2f8f3b2a,0x2fab0df9c9cfc239,0xdffc54f1b9af1b2,0xb1e23303b03b33eb,0xffcc7fbbfceb0dfb,0xcfc90b0b900e29d7,0xb06e0df22021120f,0xbb3e00bfc95f001,0xd7ffc00bfc0b0b0e,0xed0b0090b009900,0xa1df64f5a1dffc0b,0xf29af204fe8f3bf3,0x1b3bf3b1b2d06fd8,0xe2d0e3b1b3b1b3b,0x92d3b1c2d9cabf9c,0xbf2d7b0df56f03b0,0xdabf1b2df0f1b1b3,0xbf0b992d0992d1b2,0x1e202d2d9ed0ba,0xb2d03b5501b0e2,0xb50e01b007b0df1e,0xb0090b00902d52d0,0xe2121202d0b0ed0,0xb1e091b6e06e5005,0xe50b50b50e061e01,0xdf4e1010550b50b1,0xbbb757544f008e0,0x41e0bb1e09bb6e0,0xbb0b55bb1e0b50e,0x50bb0df2e2121022,0xbfc8cfc8c47f757,0xe0d7ffc2e09fc8e0,0xb55fc1e0b50e00b2,0x1e2390df0bfc2e0,0xb0df05e21e02022e,0xb8cb2f8c6cf5e0b,0xd7f9e01e0b390df,0x390df2e0b1e00b2e,0x5b0e25b0e2f5f1e2,0x34b8c755b535b5b2,0x2fc202095b203032,0x50b5b5012100224b,0x1b0e21210220fc4b,0xe00b2d0e757501b0,0xe00b1e02d1e092d6,0x2d0b0b552d1e0b50,0x15b18c8c71c8c70b,0xd1e73b0e73bf775b,0x505751c0e79c772,0x1b2d2d7070973b07,0x50b0b7755705501b,0xe21e022e01e22d2d,0x91df9e07e55e0505,0x10e50b551e062e0d,0xe0505e11e012e01e,0x54b558c0df575755,0x51e042e0f91dfce0,0x2e01e38c0df50e4b,0x75755e0505e31e03,0x2e01bce05ab551b5,0x15111b59ab951e05,0x194f2e11e012e00e,0xdfee07e55e05052e,0xe54b551e062e00a1,0x35931313134b1df0,0x1c59361f4c0e30e0,0x9ab4c1c1c0d9f1c5,0x3c54c0e4bab54e0,0xdf4c082fab1e091e,0x1e14c1eab04001a1,0xc5e0505e11e012e0,0xde090e4b4c94c994,0xc994b991e043e04c,0xb2121210225b1df4,0x52f0200f6f0251f3,0x1c51c501b924c1e2,0xf3e04b4c33f0016f,0x4c1e4b50e095e091,0x4b04b090e09003c5,0x76f03f2eafb7f24c,0x3fc5f2aafd5f2993,0x24cbb22949f4c225,0xf1b001be9f9924b9,0x23ff1f3a1df27f65,0x82f4b4b4c94c994c,0xa1df4c0bb0090df9,0x82f4b04c904c901,0x944c94b82f4b491e,0xe174f2e14c994c9,0xe21e315f3de1faf3,0x4b4b76c4b7bb76c1,0xe242e26c25e30e17,0xc0e3baf336c2e4b1,0xa457c45443533530,0x51d0e353533aa663,0x4410c42e1caf30e1,0x1e4111e36b47438a,0x221e42e341e34115,0x477aa1e477daf71c,0x454411445445471e,0x10b1df44db44db5e,0x88f2f5d56b357c74,0xf5d401df22a2f7ca,0x7c0d7c0d5d5d1b1d,0x7c7447881417c144,0xf4aa995c2f55da2f,0x7c447c7c44547ca2,0xb1df50d227c7ca2f,0x6611447c0da8b552,0xa7ca66a6aa5a5544,0xa66aa7c447c5a4a4,0xe13b1df34e151d6,0x47c3e371e311410c,0x70e3741e6b7c4774,0x71146b547a7c3383,0x734b1df7c6b0e343,0x56b3159a9a97cdb5,0xae1faf34e11da2f3,0x1df2e315f342e10c,0xe6b7c47447c1e37a,0x4be342e37c30e140,0x3baf550e17c446b4,0xc55c75722513f753,0xbbf5555f5c55f575,0xe533ebebec5b5c5,0x1f5b22da1dfca1df,0xb5c5b1b1df0b1df1,0xf4b5b3c555f550f5,0x5c34b1df112355bb,0xb1df3bbf4b355f53,0x24b2540f25c2eaf5,0x55f54bbbf4b5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 248 = stop_d_7.length := by decide +kernel
def stop_d_8:=[[w76,w21,w1,w4,w0,w3,w2,w5],[w76,w1,w4,w0,w3,w2,w5],[w61,w1,w0,w3,w7,w2,w5],[w156,w1,w0,w3,w7,w2,w5],[w29,w33,w1,w0,w3,w2,w5],[w29,w12,w1,w0,w3,w2,w5],[w29,w1,w0,w3,w7,w2,w5],[w29,w1,w0,w3,w2,w5],[w158,w1,w4,w0,w3,w2,w5],[w159,w16,w1,w4,w0,w3,w2,w5],[w159,w1,w4,w0,w3,w2,w5],[w22,w21,w1,w4,w0,w3,w2,w5],[w22,w12,w1,w0,w3,w2,w5],[w22,w16,w4,w0,w3,w2,w5],[w22,w1,w4,w18,w0,w3,w2,w5],[w22,w4,w0,w10,w3,w2,w5],[w245,w1,w4,w0,w3,w2,w5],[w20,w33,w1,w4,w0,w2,w5],[w20,w12,w1,w0,w3,w2,w5],[w20,w16,w1,w4,w0,w3,w2,w5],[w20,w1,w4,w0,w10,w3,w2,w5],[w20,w1,w4,w0,w9,w2,w5],[w20,w1,w0,w7,w2,w5],[w41,w1,w4,w0,w10,w3,w2,w5],[w41,w1,w4,w0,w3,w2,w5],[w33,w19,w1,w4,w0,w3,w2,w5],[w33,w1,w4,w0,w10,w3,w2,w5],[w33,w1,w4,w0,w6,w2,w5],[w167,w12,w1,w0,w3,w2,w5],[w59,w21,w1,w4,w0,w3,w2,w5],[w59,w16,w1,w4,w0,w3,w2,w5],[w59,w1,w4,w0,w10,w3,w2,w5],[w59,w1,w4,w0,w3,w2,w5],[w252,w21,w1,w4,w0,w3,w2,w5],[w27,w21,w1,w4,w0,w3,w2,w5],[w27,w12,w1,w0,w3,w2,w5],[w27,w19,w4,w0,w3,w2,w5],[w27,w1,w4,w18,w0,w3,w2,w5],[w27,w1,w0,w3,w7,w2,w5],[w27,w4,w0,w3,w6,w2,w5],[w132,w1,w4,w18,w0,w3,w2,w5],[w31,w1,w4,w0,w3,w6,w2,w5],[w31,w1,w4,w0,w3,w2,w5],[w28,w1,w0,w3,w7,w2,w5],[w21,w1,w4,w18,w0,w3,w5],[w21,w1,w4,w0,w10,w3,w2,w5],[w21,w1,w4,w0,w3,w6,w2,w5],[w21,w1,w4,w0,w3,w9,w2,w5],[w21,w1,w0,w3,w7,w2,w5],[w265,w12,w1,w0,w3,w2,w5],[w174,w12,w1,w0,w3,w2,w5],[w269,w12,w1,w0,w3,w2,w5],[w12,w19,w1,w0,w3,w2,w5],[w12,w185,w1,w0,w3,w2,w5],[w12,w50,w1,w0,w3,w2,w5],[w12,w1,w114,w0,w3,w2,w5],[w12,w1,w140,w0,w3,w2,w5],[w12,w1,w0,w71,w3,w2,w5],[w12,w1,w0,w10,w3,w2,w5],[w12,w1,w0,w3,w54,w2,w5],[w12,w1,w0,w3,w6,w2,w5],[w12,w1,w0,w3,w9,w2,w5],[w179,w16,w1,w4,w0,w3,w2,w5],[w179,w1,w4,w0,w3,w2,w5],[w19,w16,w1,w4,w0,w3,w2,w5],[w19,w16,w4,w0,w3,w2,w5],[w19,w26,w4,w0,w3,w2,w5],[w19,w1,w4,w0,w10,w3,w2,w5],[w19,w1,w4,w0,w3,w6,w2,w5],[w19,w1,w96,w0,w3,w2,w5],[w19,w1,w0,w3,w7,w2,w5],[w19,w4,w0,w10,w3,w2,w5],[w109,w1,w4,w0,w3,w2,w5],[w109,w1,w4,w3,w2,w5],[w68,w1,w0,w3,w7,w2,w5],[w78,w1,w4,w0,w3,w2,w5],[w16,w50,w4,w0,w3,w2,w5],[w16,w1,w4,w0,w10,w3,w2,w5],[w16,w1,w4,w0,w3,w6,w2,w5],[w16,w1,w4,w0,w3,w9,w2,w5],[w16,w1,w0,w3,w7,w2,w5],[w16,w4,w0,w3,w6,w2,w5],[w183,w1,w4,w0,w3,w2,w5],[w50,w1,w0,w3,w7,w2,w5],[w50,w4,w0,w10,w3,w2,w5],[w137,w1,w4,w0,w3,w2,w5],[w38,w1,w0,w3,w7,w2,w5],[w26,w1,w0,w3,w7,w2,w5],[w26,w4,w0,w3,w6,w2,w5],[w1,w113,w4,w0,w3,w2,w5],[w1,w292,w4,w0,w3,w2,w5],[w1,w57,w4,w0,w3,w2,w5],[w1,w195,w4,w0,w3,w2,w5],[w1,w4,w142,w0,w3,w2,w5],[w1,w4,w319,w0,w3,w2,w5],[w1,w4,w39,w0,w3,w6,w2,w5],[w1,w4,w39,w0,w3,w2,w5],[w1,w4,w18,w0,w58,w3,w2,w5],[w1,w4,w18,w0,w10,w3,w2,w5],[w1,w4,w18,w0,w3,w6,w2,w5],[w1,w4,w0,w98,w3,w2,w5],[w1,w4,w0,w100,w3,w2,w5],[w1,w4,w0,w82,w3,w2,w5],[w1,w4,w0,w118,w3,w2,w5],[w1,w4,w0,w17,w10,w3,w2,w5],[w1,w4,w0,w17,w3,w2,w5],[w1,w4,w0,w58,w3,w2,w5],[w1,w4,w0,w45,w3,w2,w5],[w1,w4,w0,w10,w3,w6,w2,w5],[w1,w4,w0,w10,w3,w9,w2,w5],[w1,w4,w0,w10,w3,w106,w2,w5],[w1,w4,w0,w3,w86,w2,w5],[w1,w4,w0,w3,w122,w2,w5],[w1,w4,w0,w3,w221,w2,w5],[w1,w4,w0,w3,w226,w2,w5],[w1,w4,w0,w3,w355,w2,w5],[w1,w4,w0,w3,w356,w2,w5],[w1,w4,w0,w3,w102,w2,w5],[w1,w4,w0,w3,w24,w6,w2,w5],[w1,w4,w0,w3,w24,w2,w5],[w1,w4,w0,w3,w230,w2,w5],[w1,w4,w0,w3,w105,w2,w5],[w1,w4,w0,w3,w365,w2,w5],[w1,w4,w0,w3,w106,w2,w5],[w1,w4,w45,w3,w2,w5],[w1,w96,w0,w3,w2,w5],[w1,w64,w0,w3,w7,w2,w5],[w1,w18,w0,w3,w7,w2,w5],[w1,w0,w10,w3,w7,w2,w5],[w1,w0,w3,w54,w2,w5],[w1,w0,w3,w8,w7,w2,w5],[w1,w0,w3,w8,w2,w5],[w1,w0,w3,w7,w104,w2,w5],[w1,w0,w3,w7,w75,w2,w5],[w1,w0,w6,w7,w2,w5],[w4,w0,w10,w3,w6,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 248) (nx := stop_x_7) (decHints stop_P 11168 [0x78b71c8b47db40e5,0xb677dc8760e57797,0x757702b2b037db37,0xd577ab870e585700,0x877857577558877a,0x2e097e010e030e08,0xe07b61e06b6b1e05,0x2bce05e31e01e31,0x5ad575751e08052e,0xad58ab855e05ab5,0xe050e03d1df0e010,0xde1df0e093e018f0,0x12e01e150e00b0e0,0xe0ec0df05e1012e0,0xbd1fbbbbe3fb2f6,0xf3f9e01e0bea0df,0xea0df2e0b1e042e,0x5bf0e050010e020e,0x50e0ce1df0e093e0,0xe21e022e01e250e0,0x1f9e07e5056e0505,0xe50b551e062e0e,0xa1f90072f8e010e,0x90e020e030e044e,0x60f0b1e092e090e,0x906e32e01e3fb91e,0x1e093e09ab5e91e0,0x2100e2cd0df5e909,0x82200cf22012202,0xb0e2091ffb222b2,0x246f8e27b40e20dc,0xb2222f02022f0f0e,0xe260f0b1e20e0cd2,0x2b7e20202e2fb0b1,0xbfb99fb2b2b00cd,0xb02b02b02b1e0bfb,0x10e020e0fb2e0b02,0xf0e050e05d1df0e0,0x7d0b1e0fb2e00a0d,0x2022e01e23c51e0,0xe040f2e0cd06e22e,0xbfb0bfb99fbd0f2,0xb091e012ffbae01e,0x20fb2e0b000b0e00,0xcd22f002f014f020,0xb060f0b60fb12ffb,0x2f02e0f280f26fb0,0x9920b2fb292cd30c,0xb9fb99fb920f00cd,0xb090909960f0b0bf,0x300fb90bfb0b900,0xe060012e04c1df2e,0x1e0fb1df81e07b44,0x3e61e07b61e06b6,0x1f5e03e682e31e,0x509e61e062e02b6e,0x5a30e68661e062e0,0xe3db3db31221933,0x3a44336b43326f4,0x3343a00334a4a033,0xa0e3a32c4aaab4aa,0x44db44343e3a33,0x2e060e00b1df8e03,0x7b61e06b6b1e02c,0x2bce05e31e01e31e,0x2c4db442c1e042e0,0x44ab445e04ababdb,0x64f740408840402c,0x4db464768b48c0e4,0x1e2f47411464461e,0x48c4455005440220,0x1e451e4748c1e46b,0x448c1e451e48c8c,0xa9f1100e12110211,0x411041102b108110,0x2e2121e141104110,0xf2f1144e20e021e0,0x2e142e12b0e102e1,0x40444b5e42b002b4,0x186e14113e404040,0x1e46e142e14112c1,0x5e40e14433544e2f,0x42e147e100f3e13c,0x343446b5e45b335b,0x40608b4fd6e43434,0x6450e640403b1df5,0xf5414fd64461e454,0x201e451e45414150,0x4544550053e45520,0x1166e1445454e46b,0xf5e1ec02fe1ec115,0xe4553350e142e1f2,0x446b559bf49bf471,0x5b4411f56f553355,0x440e6b3c49bf4e2f,0xbf446b4435343435,0x2e067e010e030e09,0x1e07b61e06b61e08,0xbce01e61e31e01e6,0x665e07e61e062e02,0x8e033e07b1e00e68,0x20fbe083e040e0eb,0x1e0664e053e081e0,0x858552e02b6e09e3,0x5850e85585855885,0xc31022b2b02b2b20,0x2b2b082b2b132b00,0xb2b4082b4042b2b0,0xe2b32b2b342b2b00,0xb0e02b20f02b0e05,0x30038b38362e2b62,0x2b02b2b8b3838383,0xb888b88b88b2b82b,0x2b02b082b88b88b8,0xb0e88b2b02b08b2b,0x4afa303044303088,0x35b31221180e3113,0x33038436b38340e,0xab88c60e30036776,0x2e383380e3836688,0xe83db338382e313f,0x2110e63116883832,0x676463610f70e612,0xe303036330e633e,0x730e630e680e390f,0x78300366ad0df0e6,0x6866356ab671e678,0xe01e69e010e067e0,0x62e02bee01e61e31,0x2e0663e0509e6060,0x1f03a1df300e6866,0xb03d0e010ebeb530,0x35390f350501b01,0xf553ab313f31b330,0x1b51b565f03f0024,0x3f56a0df55da0df5,0xab06520f01b034f2,0xdf5ab6a0dfab560,0x16122116633113da,0x36b65b340e355361,0x303395f335350e36,0xe3530c0e385f0e30,0x7768fe4f798f75b0,0x98f5b33fec3a0033,0xabab5b5b68f55b5b,0xe068fe4f35b35b5,0x3e060e018e010e03,0xe06b0e0cb1df0e04,0xe06e32e01e31e060,0x2e052e02b6e054f5,0xab55ab68f57575ec,0xb51e0ab2e0ec0ab5,0x3095306068f50ea,0xe0f2321131331663,0x650e3663347f5361,0x32b3503566336b53,0x4530030eb3533003,0xe35382e353455484,0x34570f4544354382,0x1313310e5855340e,0x3c1df736180f2321,0x30309a3030daf633,0x6b6b3650e394b1df,0x43f335350e3cb633,0x383343cb3e303033,0xeb3ec49dcb4cb44,0xb7b4cbcb44cb3003,0x5cb340e34abab9da,0xe014e09d0df5cbcb,0x44e0eb001ae0c2f4,0x300e343f333e02c,0xe02bce092e32c2e3,0x2c42c442c1e08042,0xdcab4e043e040eab,0xdf3c2c44ab43c40,0xe29b2212e211e27d,0xa3fa3f222b0e22b0,0x9e27b41e2dc0b1e2,0xf0b4e26d2e22b228,0xb1e81e2bde2880d,0xe0b5e2b1e0b880df,0x1c8bdb7144880df2,0x6e5f8757750e48b7,0x8478a747b677dc87,0x4875b775b0e48787,0x44883e7cb4779d87,0x218aa6aa88774747,0xaa97f4a5b33a4a12,0x4aa4a40ea44aa6b4,0xa9d4aa4a4a4a44a4,0x5b4a40ea4aa4cb4a,0x8aa44db3e40d445b,0xba533a4aa44a1221,0xea7acb6aa6b6ba6c,0xd5b5b0daa0d5ba81,0xb47cb4744a0e4cb0,0xcb4aa31fcbaa5ba5,0xacb1da9d1daacb4a,0xa0e400d2a20d0a88,0xcb31fcb55b0a05b5,0xcb46ba6b6b9d1d6a,0xfa48a4a84a4a47b6,0x8a4a4a4a4ae2f441,0xf0da0f5b0df5b877,0xcbcb44cb0d5b5b0d,0x485b775b440d1d44,0xb445b49d87cb471e,0x4cb44cb0e45b1d4c,0x4cb748b41c0e4cb7,0x644dc446e6f44547,0x7441220e1448477b,0x4772e46b47447733,0x41414471e471e477,0x1c466cb741417b7b,0xe47b0e45474748b4,0x717b644dc446e6f0,0x5335441220e14484,0x7644646446b470e6,0x144744640e644774,0xb0e1cb2e120e120e,0xf41e17b41e190e12,0x117b41e1dc41e1b9,0xe20e10e233e20e12,0x3388e10c1183e164,0x3434343444b5e40c,0x6e163e1fcf6113e4,0xe63663e161164e18,0x5ee62e185e153e18,0xb48b42e66b3e6343,0x461e4545464cb648,0x45664661411e6dc6,0x465632e644552121,0x641e64640e66b0e6,0x14f1df01e1ec2e1,0xe1210100e1eb311,0x7d0b1e16d1df0e19,0x2f30e153e13c51e1,0x751e21e310f3de13,0xe154b55fa0df575,0xb51e262e2a5f25e3,0xe1ec5e1fa0df50e4,0x4e1df1df2e131132,0x10cae132f34e13c5,0x47445363362e342e,0xf30e146b551b0df,0xdf446b44be342e31,0x6cb648b48b4661b0,0x18b41e61e454541e,0x2121660e452e6416,0xb0e6465632e64455,0x3113641e64640e66,0xdf44db6057e01535,0x3c4db0e6bdb4ea1,0xb3030e00e352f730,0x502b4e042f0053d,0xab08c00dbdb3e050,0xb0078f500cc053f0,0xebdb1378fab06bfa,0x52e022b22b001355,0xf474cc84f7651e05,0x6b6bfab65fa1dfc5,0x3307b678f56b76b,0xb33003b6f5351f73,0x502b053db3db3d,0x2bfd0df0010f010f,0xe00e502b50a6f2b0,0x56bf5578f5757551,0xab6bfab505050505,0x1f76a1df8c1278f5,0x3d0b3f0550e0122,0x1f70e5eb5780df50,0x554d1dfa4f979ac6,0xf50b77d0bc80df0b,0xe8f0252723c5e80d,0xb2f00c6f2780df30,0xdf5520b28c28c22,0xe565f003f0e078,0x9ce80df57575050e,0x3fb3f09c5c80df55,0xb0d6f3b05050505b,0xf0b5503b055d0f03,0x7db7e80df50bc80d,0x567b6167b61e8bdb,0x55e61e8b0e68661e,0xa710ffe63e59e61e,0xa4111e41220e17a8,0xe65335117bcba74,0x70e6464cb670e6b7,0x446688771c8b78b7,0x87577547cb474646,0x8777b6777b474e5f,0x141fa7a117886dc,0xb84fdb7500544022,0xdb4558dbdb00700d,0x4771cdb3c4db0e6b,0xf8c1c55db2c0e545,0x1c1c8bdb8b1c1cf5,0xdbdb45457676442c,0x419f2cdb442c8c44,0xdbdb7b6dbdb7b4db,0xb037db32c2c6dcdc,0x43e50e0755702b2,0x55ab570e60e50070,0x858b70e575547456,0x1e56760e56850e68,0x65754540e56655ad,0xaf1b17586dc0e57b,0x1b75599711ba0f7c,0xf7eb51b5075f1df0,0xe50d1df1b0701b61,0xfb50b77d0b60f1b2,0x58cf5f8c557753c5,0x9fb8cd1f8c09ff4f,0x1b551b55fb8c58c9,0x5fb5955975575755,0x1e595950e6d560f5,0xfbfb65fbfb99fbfb,0x3e20e1fb59fb9565,0xb0e22b0e280e21cf,0xb41e2dc0b1e21e12,0xe22b3e212122117,0x21212138f44e20e1,0xe2b212121212212b,0xe0b38f438f4438f1,0xe42b2b42b442b40,0x2cf4e121138f440b,0xb0e1761df81e1d9f,0x41e162f4112b0e12,0xf222e1217b41e1dc,0x44e20e10e232e207,0xe42b332b8e12b3e1,0x23e43434343440b5,0x79f11e2f9f0e211e,0x8222b0e22b0e2822,0x27b41e2dc0b1e26d,0x4e28b2e22b3e283e,0x8b88b88b1e2bde26,0xb8b5e2b8b0b8b8b8,0x91df89b82288b0e0,0x82122188b06f822a,0xf20af0c288b259f,0x42770df8620e10ce,0xb2b888b0e1cb8868,0xb44881e488b982b8,0x8118811440b8b0b8,0x48b18414810c10c1,0x81e48b88b88b8b41,0x4484488b8b70f484,0x3e12184480e48848,0xe10e232e29b2212,0xe180e1c9f3e144e2,0x40e1cd91e14cf2b1,0xbf1140e140e140e1,0x40c330c42e149e1f,0x3e43434343444b5e,0xe233e23e12120e1,0x2b0e182e164e20e1,0x40e140e140e190e1,0xb42e14ae181140e1,0x4343434485e48338,0xb3e22e1221213e43,0xd0df44e20e10e29,0x121212215cf210e2,0xe29b212219b2122,0x290e22b0e280e29b,0xc40e20b0e21e140e,0x9b49b449b0c2b2b0,0x2b42b449b44b0b0b,0xb81e29b449b0e40b,0xf29b2b2822882289,0xb29b0b620e8b2bf0,0x88b12861df812688,0x20c22b288b289f82,0xb88b0e28b20b2828,0xb8848b4818b981e2,0xdc0b88b0b8b7b488,0x8b888b81e2b8b48b,0x88b88b8b9b888b88,0x8b2b0b2b8b2b82b8,0xb0e207f288b0b80b,0xf29b2b22e8228229,0xb29b0b820e9b2b46,0xe9f17f2fc0df89b0,0xf9b129b9b1259f82,0xb29b2820c22b269,0x8ae0df1e2b80e282,0xb0b0e9b89b0e89b,0xe2bcd90e9b89c0df,0x89b9b99b75f2b9b0,0xe0b7b49b819b484,0x82b82b9b48dc0b9b,0x9b80b9b0b82b0b2b,0x9f17f2fbf125cf21,0xf229b3cf2289f82e,0x80f20e1df0c29b99,0x6cb429d4b620e10c,0xf127f0c12e811811,0x80e1414141410cf2,0xb4cb481e4893f80c,0xc2b0c993f449d88c,0xcb1e4cbcb993f2b0,0x9d4b0b4b7b4cb4cb,0xb4b4cb44cb44dc0b,0x29b232cb44cb0e44,0x2b2b29b2b2b2322b,0x2e2b22f0202b229b,0x22a0df9b0e2b20e0,0x20c20c272f90e2b,0xb2920c3102b01230,0x82b2b002b920b29,0x9b999bb5f2b2b02b,0x2b2209d4f0b0b9b9,0x2b09b2b2b02b09b,0x42b1042b409b2b2b,0xb9b0b9400b2b2b0,0xb22b212b222b19b9,0x222bc2f020e0222,0xb2b420e02b2b202b,0xc0c127f0c142b422,0xc12b932b3102b110,0x2b9414912c4140,0xa6f2b2b02b082b2b,0xd4f4b4b2c42c442c,0x442b0402c2b1104,0x42b00e402c2b402b,0x40dc0b0e2b07b42b,0x2b32b2b32c442c0e,0xb202b022b2b1e04e,0xc362e2b62b0e02b2,0xc3102b0133003830,0x2b82b83ab30c3830,0x889ad2e82b91e2b0,0x2b02b00e2b098d4f,0x2b042b40ad2b02b0,0x40dc0b0e2b07b40e,0xcbaacbaaad88ad88,0xb33a4a11a2a7f2a1,0xa44aa6b4aa87f4a5,0x4a4a66aa44a4a40e,0x4aa466aa73f4a64a,0xe40d445b5b4a40ea,0xdf26606cb6644db3,0x60603e61066266c1,0xa47b2e66b2e68665,0x5e6a4a4a4a41e6a4,0x49e688b448b8b3e5,0x6a1e683e654456e6,0xf1a11acbaa6a64aa,0xaa44aa5b33a3e1b7,0x44a62e1a4a4a87f4,0xa6b4a611433a66aa,0xe1a1a0e1a4e166a,0xe4141e15ba1a0e1a,0x8a4a7b48aa0e46b3,0xadcf5ba0e181a881,0x6ba884a7b484a5b8,0x8a844a1a4146ba6b,0x70df46a0e14a4a44,0x90df181db16684a7,0x84815b190df116f1,0xb4416b418190df81,0xf484db1e485b8db5,0xb48445b4486b6b70,0x80e18184480e46b6,0x6b481e4881e383e1,0xe187e11af84e141e,0x42e187e137f3e164,0xb70f48481e488338,0x4436b343438440e6,0x4e17c1df1618446b,0x1a8e11e686465636,0x81151e16161a1a1a,0x669a0df0e640e161,0x66b6a1e6a4a8a335,0x112b1a0ec1a66b,0x3636eb3a0e03311,0x7a1dfa4aeb3a0060,0xa13132e1a0e14a5a,0x36410c4e157f31a1,0xd0df4544b6f35636,0x33436cf343511458,0x1df6656b66b53366,0xe650e650e64e17c,0x661121215e680e68,0x6618a1a81a1a1611,0xb8b20e5251120e61,0x684e626266828b28,0x3e61e52e6f80df3e,0xeb0e50e1ec550e68,0xdf0521e501f05303,0xa1df4a1df55023f1,0x115e5baf0e590e55,0x12153157f3151155,0x55116f5b15b37f12,0x3f0e5220e5331e51,0x50e12e56d0df3e5d,0x1b28cf7cf3535353,0xe58d55625265e0f2,0x8e65664e1610e610,0x15515518b1a16161,0xe166166188b18b8b,0x2e69a0df3e683e60,0x73f3e68a8a88a5a5,0x6e10e683e61e566,0x61e101e18c1df161,0x680e640e6560600e,0x10fe1666b2e67b0e,0x50e631e62e185e15,0xe670f0e680e640e6,0xe66b3e63435666b2,0x4656360e12af3e10,0xfe166b6670f686,0x43562e170f5e13af,0xe070f646b4665363,0xeb31e221f0e2520,0x290e25af23e1010e,0x12121220b0e250e,0x10e0112200bcf02,0xdc0df321212121,0xdb0df8c6af200233,0xb4b0b0b0b0df4b8c,0xacf2030303031104,0xb0b4b20204b22020,0x2332e00b0df4b0b4,0xe3131030239c1df,0x40e353131e013135,0x3303306350e360e3,0x2e367f3e31e01e35,0x3033003030030305,0x39e530035303300c,0x410e58d550303030,0x40e14334481e42e1,0x1ecf1183e1662e46,0x7e177f6e142e142e,0x46b5e4db33842e14,0x62e1a3e434343434,0xbaa4aa66a46aa44a,0xa6b4a611433a4aac,0x1a11a8a1a0e1cb6a,0x114141e15b2e1a0e,0x97f4aa335b46b2e4,0x44a6b4aa44aa44aa,0xa0e0334a4a01101a,0x1143a00300353a43,0xa1a2e13c4aa6b4aa,0xa1a1e1a0e13133e1,0xb33db4146e17af31,0x326f433434116b4d,0xb4436b4334433443,0x3a3003677603303d,0xbdb6334340030035,0x3133db356dbdbaba,0x3db33db367f33131,0x3db830c0e321212e,0xad33dbdb9db35b0e,0xdad36b6b33443343,0xb7d1dfbb55b995ba,0x5b030355b5bba0f5,0xa1dfbb02025af5b5,0x7d0b60f4b55b0e10,0x5b77f13c5fb90b5b,0x7f00f7af3116f5b1,0xb11212100f300f1c,0xb5bfb1fb5b191195,0x22ccf5b13f3300f5,0xf4b4bfb98c99fb8c,0xb35b35b35b0e1960,0x4b249fb292fbfb35,0xba2b41fb99fb9942,0x5a441faef1df4a12,0xbeb4a3435a544343,0xc52c4ac3f45a0e17,0xf0e0df310c1db13,0x313100f300f1c7f0,0xb412c0c0c10c42c1,0x8338db5b335b4416,0xf6b6b2c4db442cdb,0x42c3432c5b0e14c3,0x2c4438af2c436b34,0xc6bc3f6b6b32c434,0xe106e12c442c443d,0x30354667b0e46602,0x6446b0e4660e1440,0xe1991df0afe17b64,0x466466563662e147,0x66436343466b6646,0x1df01e152e1460e4,0x10100e1eb311016f,0xe1991df0e190e12,0x77f01fe151150e15,0x17e51e21e35352e1,0x1e262e29af25e30e,0x1df1163e10e54b55,0xe1503fe1511fcf79,0x5335be60e162e185,0x435666b3e6874488,0x10e64611e66b3e63,0x560603e606262606,0x2e67b0e610e64616,0x5e40e64661e4666b,0x5e64ce63e43e55e6,0xe10e00e643e61e4,0x3d0101150e1bd1df,0xe190e1211eb31100,0xc51e17d0b1e1d7f0,0x1100f91df0102e13,0xbc0df37e10e010,0xbd91dfc6f2020233,0xb0baa0df4b09fbbb,0x30303031104b4b0,0x2020422020e91df2,0x1aa0df4b0b4b0b4b,0x51e1bf1dffd1df4e,0x11018f1df01e13af,0x1fb11210100e1eb3,0xf2e13c51e17d0b1e,0x3e197e1aaf30e137,0xb1e21e308f30e14b,0xe190e4bfb9fb99f,0x43e21a1dffb225e3,0xdf6e1fb994b991e2,0x131138e1402df202,0xaaf34e13c54e12c1,0x1e382e342e10cce1,0xe140e6b2c42c442c,0xb4e345e342e32c30,0x31e02c446b4436b6,0x62e31e0366336603,0x3136600232300633,0xe340e3131e013661,0x3066336b3664af0,0x3030303a1df33006,0x63000e603600c303,0x66f40df2b0df6767,0x30ec3f40df67a0df,0x87a0df8660306630,0x2e30331e02b0df6,0x23103092e393e31e,0x60e393630029f233,0x3531310e3131e013,0x300303060e36b36,0x343033093033003,0x34ed9db94db44930,0x8149449440303030,0x4868b4ebf4cb8148,0x7f44844547a1df46,0xf288281088b64468,0x1867b80e41608b06,0x6b882e6550808551,0x68b8b67b6866b86b,0xb8b5ebf8bbafebf5,0xb8b66888b44ebf88,0x6846644665650e68,0xe655685445568668,0x8cbadd0df6864840,0x84a4a4a848a4a4a4,0x2a100e8a4a848a4a,0x7bdb4a140a39f288,0x1a885a05b0a55b1a,0xb86a6b86ba646a14,0xdcaf8b0df5b8dbd,0x8448844885b8b0df,0xdb1e485b8db5b448,0x5b848445b488db84,0xdf616033084480e4,0x30e6daf1e6165b1,0xdf626001e6838330,0x6602b602616004e1,0x82b02b8b0050500,0x6561e0660e066066,0x2e67b0e6eb0e640e,0x90e683e61e00e66b,0xe6866060605052e6,0x2e166e161e101100,0xf6110062e183e100,0x1101101e1005e1d,0x1011081011001050,0x640e6561e0660e06,0x3e640e61e06e680e,0x60604052e6bd0df,0x31eb531000e66b66,0x30e00e3cf1df5331,0xe0bc1df3e053db30,0x44510f053e0502b4,0x55e046b0e53c45db,0x80ca1df0505000e,0x3305ab073f500660,0xdf2e616eb6eb6160,0xb3db8330032e6da1,0x60260026003e68d,0x5050cc1df58b006,0xe066066082b02b8b,0x80e640e6561e0660,0x1e00e66b2e67b0e6,0xe6060668050558e6,0x4e640e68b8b0e680,0x1e8b68b8b0e68855,0x565614641e688b55,0x2e6cb0e69d0e6db6,0x681e684481e51e64,0x2121550e640e61a1,0x44641e688b551e8b,0xcb0e66b0e6765636,0x481e566cb1e64646,0x6f686dc673f1e684,0xa151102df5a136f3,0x20552c2c0e545455,0xf8b552d1df536f20,0x51e42c2c36f8b36,0xfd8f500600565650,0x63c4556b554db563,0x442c5440e5445565,0x6dc58d56652c442c,0x6e100ce1011052c,0xc001100110011011,0x110a9f10110010e,0x471e4551e050e041,0x65446b558bf48bf,0xe42b1df1b1df551e,0xe6b7b68bf464f5b1,0x46b4405040405643,0x33c1df7303308bf4,0x39cfdb13971347f5,0xb053db3db3db3300,0x22b19002b502b2,0xb9009090049f922b,0x50e05502b5092b02,0xe959757955080e08,0xb090e068595ed550,0xb690e56547eb9557,0x505656b6b996b77,0xe186e19589850505,0xe1000fe1df1df7,0x1b9f47e16d1df1e1,0xf338cb460e46442e,0x46b1e4e6f2e4cb0d,0xe4640e144030354,0x343343347b61e46b,0xe411e414801fe434,0x7788e4ef1df447b0,0xf9b0df7240424048,0xbae479b0df1c7d1d,0x450e4c0f8e41e74c,0x6441460e410e4040,0x1848ce4646b2e47b,0xaa56fff1df0e861a,0xdf83ffd83ffd2121,0x44cb0dcb0d83fcd1,0x4cb474414461cb16,0xa53351e49dcb4cb7,0xf5dcb6cb0e6b9d6a,0xba4cb4a5d33f9b1d,0xdcb9dcbcb4cb31fc,0xcb84fd4fd4cbcb49,0xaf46814cbcb14884,0xcb445d11f4002dfe,0xd8fd83f81e497f44,0xf5d283f0fd283f0f,0xcb5d83ffddd1df83,0xcbcb440ecb44cbfd,0x8144641cb1cb6844,0x5f80e4cb485d8faf,0xb1df55d49d88cb4e,0xcb31fcb55d044f08,0xb46bcb6b6b9dcb64,0x4cbcb4cb44cb7b6c,0x8ba4a8b4cb44cb0e,0xf4102dfa42e64a66,0x64a66cba4acb4a50,0xd0a2a08b68b8b0e,0xdf8bed1df4b0df52,0x66cbcb44cb8b54b0,0x65614661a1e68b8b,0x69d66cb6db464465,0x41acbcb5a05b0a55,0x5666b1d6ba66cba1,0xcb64cb466556cb44,0x2df1187e11af8ae1,0xf1e100e1002fe120,0xe142e1cb5e1fd1d,0xe4cb815f71e315f7,0x443e6bcb4cb4cb71,0x60e4cbcb57030357,0x7643e6b7b6cb4cb7,0xcb446b4436b34343,0xa1a13133e1a1a6e1,0x13e1df311010a1a1,0x3da1df3611410c4e,0x6b05f4db4451f376,0x3eb3a30030eb3a4,0xc4aa4aeaf53a0060,0xf3435b11a6b6baa3,0xb6b33cb63343ab1d,0x1330e636305f6b66,0x10e3030335331313,0x35363633660c3212,0x30530e55d0df0e57,0xf53a001003131300,0xe6ab575565787fa,0x8d66b533cb633435,0xe303051e3a3a0e35,0x1f3733530c321210,0xec3a7758f1d7bd75,0xabda9b1df53a3003,0xdf33aababaa58f5a,0x6b6b33cb63343bb1,0xe0101e11e058f1d6,0x4f1df5e06e12e012,0x10f2e042e02bee0,0xb0df4744510f2e06,0x42e010f1e046b553,0x60e040e0db1df2e0,0xdf446b44006b0e0,0x133003637603303b,0x868338334af71388,0xf4f0f4f00602b063,0xb2b8022b0022b0e0,0xe602b6082b2b02,0x667667b766476650,0x5004500556866867,0xb88661e050600500,0xf0e867b6866b76b6,0xe01e31e086884d0d,0x5f1df5e06e32e012,0x6082e052e02bee0,0xe058558575757b2e,0xe040e082e082e081,0x850e85006b0e060,0xe01032e06335361e,0xee0663366dcf3e32,0xe02b4e010e03f1df,0x565652e012e06062,0x40e059e056566556,0x65ab560050e060e0,0x2fe10102e101105,0x110e01000f001010,0x11041100e101100,0xf460e4645b005b41,0x44005446b5e464,0xe4641e0404004004,0x31e03e47b61e46b0,0xe06e32e01032e01e,0xf2e062e042e0405f,0x42e041e04ab5e474,0x40e060e040e012e0,0x100e15111e03e400,0x2e1ecf3e12e012e0,0xe02bee06f1df5e06,0x564652e062e06062,0xe062e051e0656656,0x51e07b61e040e052,0x2df005646b46006b,0x3593131310e03330,0x1df00938af2c0e30,0xfdb5db5402bbe07f,0xb2cdbdb53f00ca1d,0x41e02c4e0eb2c0a,0xc42c0e6bab400404,0xfab002c41e040e03,0xdf303302c1eab0c3,0xb2c1330036cf3ab1,0x4326f432c435913e,0x8f008f002b02b043,0x2c0022b0022b0e00,0x2b402c2b004ed0df,0x1df6ba1df9009440,0x4f86f6d2f2c1dfeb,0xb2c419f2c42c42c8,0x9004400594c3faba,0xfab641e090400400,0x7b62c46bab6b6bc3,0xc4ab43d0dfab2c44,0x2e012e0101e11e02,0x2bee08f1df5e06e1,0x2c96f2e062e042e0,0xc1e040e6b2c42c44,0xe040e02c2e042e02,0xc446b44006b0e060,0x5133003535303302,0x53ad38355131c1df,0x250e050500505053,0x50ad2b02bad02500,0x560e560e5001e505,0x5005005004500de,0xb61e56b0e5651e05,0x63361e00e58d557,0xfe063362e32e012e,0xe062e06062e02b05,0x51e0656656565652,0x60e040e052e062e0,0x1e0565ab560050e0,0x5fe05e3032e01e3,0x575010f2e052e02b,0xe0ab5ab55ab58f57,0x7b61e040e00c1df9,0xf50eab5006b6b1e0,0x1402df111af6e158,0x42e1cb5e1bf1dfee,0xb4cb44cb15f3315f,0x36b34343cb40e6bc,0x1df12121cb446b44,0x1b7f181512b1617c,0xb3f1df251126610b,0x28b25c1df8b266f2,0x865656628b26606f,0x68a0df66f80df686,0xdf0b665562b52b5,0x1df512f80df60b8a,0xc1df0252525512ad,0x2ccf21b22002530f,0x50e0eb0e50e0525,0x6f0e590e5b3f1e51,0x50524f050e07e5f,0x50505058b50be50e,0x540f03b0ec1df3b0,0xdf511e58d5560506,0xe52d1df5e515ed1,0x6afe3f1d1dfd91df,0x2e50507e5fb99fb,0x57d2e5fb55f8f505,0x5e58b9e599e53c2e,0x60e565fbfb99fbfb,0x12e5115110e5fb55,0xec1502dfec3e1df3,0x5b15b15b12121ec3,0x25590f33ec50e151,0x6c7bf576c56c7572,0xec56c5a80df557bf,0xf5554f085f303eb5,0xf5b02029d1df8d1d,0xc95bdd1dfcd1df21,0x5b3c57bf5a0f5b96,0x1557d0ba80df4b0b,0xf1e1df353535350e,0x4b26580f26c22e1d,0x7bf54ba80df4b562,0x330030af30e1df3,0x993ab372f39330,0x9972f76f00ac1df9,0x2a0dfabab72f972f,0x72f090cd922ffb09,0x10903d9b9b0909b9,0x2f9972f99609b069,0x1df027cf21e1df27,0xdf6e1df12a1f309f,0xe91df25af3b120f1,0x22acf2f3f09e1df0,0xa1f3b920b2fb229,0xdf7e1df53b3b23f0,0xdf3b61f3b530f2f1,0xf3be1f0be1df0ec1,0xf0b0bfb9fb99fbd6,0x1f0e053b0053b960,0xb03b003b003b91f9,0xf0b53b0e0993b03,0x3c5fb90b3b7d0b6,0x93b12ffb0093b90,0x90bfb0b990fb3bfb,0x8cfa5f2e1df9affb,0xa1f9a1faf1dfa1f9,0x1df04f8e1dfc91df,0x9fbfb991a1dffb48,0xf934f0ea1f99fbfb,0xb94ff1fae1dfdc1d,0xb9960f0efb9fb99f,0x1f99fb99191f93df,0xffb69fb12ffb1e9a,0xfb99fb996fb9fb60,0x1023e01022e02121,0x6e0cc0df02121212,0xfc8c1d1dfd5f2e05,0x3e01e0bca0df0b8c,0xe00b2e09e1df9e01,0xb91e0fe1dfee1df3,0x7d0b1e03c51e0f,0x22e01e2ca0df2e0b,0xdf06e22e012e020,0x5750b3f3e052e01a,0xf3e050b55ba0df57,0xe052e0be1df9e028,0x3c51e090e01f1df2,0xf50e0b5007d0b1e0,0x1502df3e1df1ba0d,0x91df1ebeb357f32f,0xaf14caaf1bcf200f,0xdf3c3c14b3c1c7f7,0x42f01f00cc1dfbc1,0xc2d1dfe8f00fc1df,0xb4bd80df3cf5f4c4,0xf10e03d03cb80df4,0xd80df3c04c07f1d,0x1df9f1df0b80df4b,0x4b043cc2f04c0af,0xdf3c4bb80df4b3c4,0x2b0d12ba15171d80,0xc1502dfec6b0df31,0xc6b0df13131ec3e,0xe15516b5127f0c1,0xf7633cf1df655335,0x7c05f577c57c7552,0x35ec57c54bf5505f,0x633ebebeca5a95f3,0xa7ca002dfff1df5a,0x4bf6ba3c505f541f,0xc543f353ec50e15a,0x537c3302df7c3537,0x4bf6b534bf6b305f,0x5f56b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 136 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w22,w1,w4,w0,w3,w2,w5],[w20,w1,w4,w0,w3,w2,w5],[w33,w1,w4,w0,w3,w2,w5],[w27,w1,w4,w0,w3,w2,w5],[w21,w1,w4,w0,w3,w2,w5],[w12,w1,w0,w3,w2,w5],[w19,w1,w4,w0,w3,w2,w5],[w16,w1,w4,w0,w3,w2,w5],[w50,w1,w4,w0,w3,w2,w5],[w26,w1,w4,w0,w3,w2,w5],[w1,w4,w18,w0,w3,w2,w5],[w1,w4,w0,w10,w3,w2,w5],[w1,w4,w0,w3,w6,w2,w5],[w1,w4,w0,w3,w9,w2,w5],[w1,w0,w3,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 136) (nx := stop_x_8) (decHints stop_P 1415 [0x9f110101010100e1,0x7b110eb102cf110d,0x6b1106b1103af110,0xe102e146f1101e10,0x106b2e102f2e1eb0,0xf10110010eb0010,0x14feb00eb4101104,0x40e6bf90df4f0f44,0x446b4406b04040eb,0xf0761df310f90df,0x61028f028f010132,0xb880f0ebd2f0ebeb,0xb06b67b057f87b07,0x36301f603307b66,0xb0063ab6c2f38330,0xb0e2feb28f006002,0x22f2b02b28f0eb0e,0xb5d2f0eb0e602b60,0x63cd90df68686ebe,0xf050eb53c6a90df6,0x8a90df8660506612,0xf0861df310d90df6,0x2bf03d12bf013e0,0x980f010f1f2bf04f,0xe7b01cf9d1f0e9f,0xb0f6bdc7b7b07beb,0x350f303301e7b6b0,0x37b3eb3066f0311f,0xb02b02b07b37b37b,0x7b7b00eb2bf0eb0e,0xb7b7b07b7b07b7b0,0xdc5e7beb12f00ebe,0xe7b02e7b0eb7b7b,0xe7fae1ac0df5e7b0,0x7b0e1eb0e18cf0e1,0xe1b0f6b1e1f9f0e1,0x54f1144f7e17b6b1,0x42e175f5e185fee1,0x34f4433f10f3310f,0x4310f40e6be90df4,0x90df446b4436b343,0x890f65fa9f8123fe,0xf0e7b180e6d816d1,0xb8d1fb2f1af8ebf4,0xf6bdc1e7ba0f7be,0x1f81e6d1e7b6b7bb,0x4ff0fa5ff4f834f4,0xf6d6d86d6d85e7bf,0xf832f89e7b0e6db5,0xe7bdc6e7ba0f7bf4,0x74f84f76fa6f64fc,0x7f51fcdb6f03fc5f,0xe7b3d7bcdf1fe1fb,0x75f53f96f1e7bdc1,0xe7bcd40f42fcd86f,0xc5e7bcd22f52fcd5,0x11e7fd5fa4fce7bd,0x192f687f92fe8f8b,0x2af5eb60e13d192f,0xb67b863f6eb520f6,0xb66b66b67b60cf87,0x144f11d5fa4f3e17,0x1f94f18c6f151d6f,0x2f1618b16616b616,0xf1892f1592f1f8f9,0x5650e616b6186f92,0x680df6870f670f86,0x6560df66680df70f,0x6b6655611f58570f,0x7b4680df66b560df,0xfd8f110e62f4117b,0xfbf490f13f5cf463,0x4e0fd0f9cf4eb00f,0xb0f6bdc47b40e1eb,0x6ff5f2e10e7b46b4,0x139f07f161f94f1f,0x17b117b41100f02f,0x162f162f147b17b4,0x7b100f62f106f62f,0x16b417b62f7b17b4,0x7b00fc2f29f00f44,0x7b4dc6b6b7b47b44,0x447b0e46b6b47b44,0xe14af0e192fae17b,0xe149f0e17b0e1eb0,0xe169f3e16b0e16b0,0xe159f3e162e1f5fa,0x8646563662e196f5,0x6343566b66b90df6,0xe1b90df646b46653,0xe6f09f1e177f6cfc,0x17b11eb0e16af0e1,0xe17b6b1e1b0f6b1e,0xe17b2e199f11c6f6,0xe17b7e189f6e16b3,0x7b447b08f3308f42,0xb343437b40e6b7b4,0xfa3f8b7b446b4436,0x195f37fc9f168ba3,0x4cf5633f3cf663f6,0x1667b7b61e7b514f,0xb8b6a3f618ba3f8b,0xb5a3f8b26fa3f568,0x7b7b0e67b7b663e7,0x7beb580f6bcf5eb6,0xb0f6bdc67b67ba0f,0xe7b56560e7b66b6,0x6dc667b6a0f7b7b6,0x60e7b665567b57b5,0xd5fa4f1169f3e17b,0xc7f47f1d5f92fa4f,0x6b1f6f1cb1ec46f1,0x81f1181f181f16b1,0xf81f181f81f1181f,0xf1cb81f1ec81f1a7,0x1cbcb16bcb153f81,0xb3cfec01f0afec0e,0xbfcb0bfcb41f1ec,0xfebeccbcbe7f6b6b,0xfebec56ff2f67f7c,0x24f7bcb7bcb16f27,0xe6b7b7b0bfcb90f,0xcbec7bcbb0f6be7f,0xbcbcb6b6bcb50fcb,0x12b100bfcb6be7f6,0x6f54f1c7f47f102b,0x1ebeb3eb310eb11d,0xb3c139f07f12c99f,0x8f002b02b03c6b16,0xf010eb0eb08afeb1,0xb02b18f018f01018,0xeb3c2b06b3c042f2,0xf067f0b9f17feb00,0xf2c2c4cf21f43f20,0xdf6b6b970df3ca5,0xf0eb0ebeb1103c87,0x81df2c06b0ebeb66,0xce0f07b2c7b05af4,0xf6b6b07b7b970df3,0x6b3c7b0b0f6b870d,0x30970df3c6b870df,0xf0133003530af303,0x329f3ad319f31067,0xeb005002b0053ab,0x5bf0105bf0100eb,0x2b5052f2b02b5bf,0xb5eb5d2f0ebeb0e5,0x580df532f5ad5ebe,0xfeb03c5480df553c,0xb0acf505050505d2,0x7b580df5d1f07b57,0xb0f6b480df56b07b,0xdf5ab480dfab57b0,0xbf8f85fa7f59f580,0xdcf79f0eeb8afebe,0x6ffbfb89fe5fe3f,0xbe2f1eeb3c7d7d3c,0x26f31ff3fecf97fe,0x7dc90df3cb5ffbfb,0xb3debeb3c990df7d,0x30ffbfb7afccf5ee,0xc7b3c7d7d7b3cf1f,0x90df3c7d990df7d3,12]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 15 = stop_d_9.length := rfl
def stop_d_10:=[[w1,w4,w0,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 15) (nx := stop_x_9) (decHints stop_P 64 [0x30ff3ff0f20f1e3d,0xb7bd0febb2f40feb,0x3d7bb4fb4f7bf1f7,0xdeb3d3d14f3deb1e,0x7b7be1f3d7b7b3d3,0xd1f02feb7b7b3d3d,0x4f7b04f7b7be0feb,0x3f7b7beb7bb0f0eb,0xbb0f0e7bebb4f7be,0xb4f7b7]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 393766931115933776
def wit : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 37) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129265__k13

theorem PEqualNP.Outside.V_meta_129265__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (393766931115933776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (393766931115933776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129265__k13.upper, PEqualNP.Outside.V_meta_129265__k13.lower⟩
