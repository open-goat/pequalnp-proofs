import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127657__k14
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
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):LN->Option LN
 | c0::c1::c2::c3::rest=>
  if Nat.blt c0 c.2.2.1&&ab0 c pq a b z u v c0 then some (c0::c1::c2::c3::rest)
  else if Nat.blt c1 c.2.2.1&&ab0 c pq a b z u v c1 then some (c1::c0::c2::c3::rest)
  else if Nat.blt c2 c.2.2.1&&ab0 c pq a b z u v c2 then some (c2::c0::c1::c3::rest)
  else if Nat.blt c3 c.2.2.1&&ab0 c pq a b z u v c3 then some (c3::c0::c1::c2::rest)
  else match rest with | h::tl=>if ab0 c pq a b z u v h then some (if Nat.blt h c.2.2.1 then h::c0::c1::c2::tl else c0::c1::c2::c3::tl) else none | []=>none
 | _=>none
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else ab2s c (p++q) a b z u v hs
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
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | some (_::_::_::_::hs')=>some hs' | _=>none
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
theorem ab2s_ok {R T t k nx pq a b o u v hs hs'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v hs=some hs'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases hs with _ | ⟨c0,_ | ⟨c1,_ | ⟨c2,_ | ⟨c3,rest⟩⟩⟩⟩
 · cases h
 · cases h
 · cases h
 · cases h
 · unfold ab2s at h;dsimp only at h
   split at h
   · exact ad0 ht hn nk (ba.mp ‹_›).2
   · split at h
     · exact ad0 ht hn nk (ba.mp ‹_›).2
     · split at h
       · exact ad0 ht hn nk (ba.mp ‹_›).2
       · split at h
         · exact ad0 ht hn nk (ba.mp ‹_›).2
         · cases rest with | nil=>cases h | cons hi _=>dsimp only at h;split at h;exact ad0 ht hn nk ‹_›;cases h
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
    exact ab2s_ok ht hn nk br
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
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 (0::1::2::3::hs) ho' fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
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

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+72,ws)
def adv (s:BS) (n:Nat):BS:=(s.1>>>n,s.2.1-n,s.2.2)
def rH (c:Nat→Nat×Nat):Nat→Nat→BS→List Nat→List Nat
 | 0,_,_,a=>a.reverse
 | n+1,f,inp,a=>
  let s:=rf inp;let p:=c s.1;let b:=s.1>>>p.2
  if p.1=65536 then rH c n f (adv s (p.2+14)) ((b&&&16383)::a)
  else if p.1=65537 then rH c n (f+1) (adv s p.2) (f::a)
  else if p.1=65538 then rH c n f (adv s (p.2+4)) (ae0 (a.headD 0) ((b&&&15)+4) a)
  else if p.1=65539 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::a)
  else if p.1=65540 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::h::a)
  else if p.1=65541 then rH c n f (adv s (p.2+4)) ((f-1-(b&&&15))::a)
  else if p.1=65542 then rH c n f (adv s (p.2+7)) ((f-1-(b&&&127))::a)
  else if p.1=65543 then rH c n f (adv s (p.2+10)) ((f-1-(b&&&1023))::a)
  else if p.1=65544 then rH c n (f+2) (adv s p.2) ((f+1)::f::a)
  else rH c n f (adv s p.2) (p.1::a)
def hints (c:Nat→Nat×Nat) (o f:Nat) (d:List Nat):List Nat:=rH c o f (0,0,d) []
def rSt (ws:List (List Nat)) (w:Nat):Nat→BS→List Nat→List Nat×BS
 | 0,st,a=>(a.reverse,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→BS→List (List Nat)
 | 0,_=>[]
 | n+1,st=>let s:=rf st;let p:=rSt ws w ((s.1>>>nw)&&&15) (adv s (nw+4)) [];gW (mW rs s.1) p.1::rSs rs ws w nw n p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n (0,0,d)
end Packed
open Packed
def g_bank:List (List Nat):=toC16 [0xfafafafafafafafa,0x3333333300000000,0x3333000033330000,0xaa00aa00aa00aa00,0x8888888888888888,0xcc00cc00cc00cc00,0xffff000000000000,0x3300330033003300,0x3333000000000000,0x3333333333330000,0xff000000ff0000,0xffccffccffccffcc,0xffff0000,0xffff00000000,0xff00ff00000000,0xfafa0000fafa0000,0x3232323232323232,0xcccccccc00000000,0xffffccccffffcccc,0xfafafafafafa,0xccccccccffffcccc,0x4444444444444444,0xff000000ff000000,0xccccffff00000000,0xffffffffffff0000,0x44cc44cc44cc44cc,0x7700770077007700,0xfafa0000fafa,0xbb00bb00bb00bb00,0xff000000ffff0000,0xff00ff0000000000,0xc8c8fafafafafafa,0xaa00aa00aa00aa,0xcccc0000ffff0000,0xfafafafafafa0000,0xcc00cc00cc00cc,0x33330000ffff0000,0xfafafafa00000000,0xbb33bb33aa00aa00,0xffffffffcccccccc,0x2222222222222222,0xbbbbbbbbaaaaaaaa,0xbb00bb00aa00aa00,0x5500550055005500,0xcccc0000cccc0000,0xccffccccccffcccc,0xff0000ffff0000,0xffffcccccccccccc,0xfafafafa,0xff00ffff00000000,0xffffff00000000,0xfffff0f0f0f0f0f0,0x88888888aaaaaaaa,0x5555555500000000,0x33ff33ff00000000,0x3232323200000000,0x333300000000,0xeeeeeeeeeeeeeeee,0x33003300000000,0xccccffffcccccccc,0x3333333333003300,0xccccfefeccccfefe,0xfcfcfcfcf0f0f0f0,0xccffccffcccccccc,0xffffcccc00000000,0xfa00fa00fa00fa,0xdd00dd00dd00dd00,0xfa00fa00fa00fa00,0xffff3333ffff0000,0xccffccff00000000,0xcc00cc00ff00ff00,0xffccccccffffcccc,0xc8c8c8c8fafafafa,0x3300330000000000,0xbb00aa00bb00aa00,0xffccccccffcccccc,0x33ff000033ff0000,0xbb33aa00bb33aa00,0xff00cc00ff00cc00,0x3333333322222222,0xffffff00ffffff00,0xf8f8f8f8f8f8f8f8,0x5555000055550000,0x8888aaaa8888aaaa,0xa0a0a0a0a0a0a0a0,0xff33ff33ff00ff00,0xff000000000000,0xc8c8fafac8c8fafa,0xff00cc00ff00cc,0x55ff55ff00000000,0xffffccccffff0000,0x33333300000000,0xbbbbaaaaaaaaaaaa,0xf000f000f000f0,0x8888aaaaaaaaaaaa,0xffffffffff00ff00,0xffffaaaaffffaaaa,0x32fa32fa32fa32fa,0x7777777700000000,0xf2f2f2f2f2f2f2f2,0xff00aa00ff00aa00,0x505ffff00000000,0xccccccccfefefefe,0xcccc0000cccc,0x33003300330000,0xff00ff00cc00cc,0xccff0000ccff0000,0xff00ff00cc00cc00,0xfa00fa00fafafafa,0xbbbbaaaabbbbaaaa,0xcccccccc,0xffcc0000ffff0000,0xcc44cc44cc44cc44,0x88cc88cc88cc88cc,0xffffffffaaaaaaaa,0xffccffcccccccccc,0xddddccccddddcccc,0xaaaaaaaa00000000,0xc0c0c0c0c0c0c0c0,0xccccfefefefefefe,0x3300333300000000,0xffffaaaaaaaaaaaa,0x3232000032320000,0xfaf0faf0faf0faf0,0xff00ff00aa00aa00,0xaaaa0000aaaa,0xccffcccccccccccc,0xfffffafafafafafa,0x3333010100000000,0xff00cc00cc00cc00,0xffaaffaaffaaffaa,0x7744774477447744,0x7777444477774444,0x5050000ffff0000,0x3232323232320000,0xfafafafa0000fafa,0xbb00aa00aa00aa00,0x5ff05ff00000000,0xf3f3f0f0f0f0f0f0,0x3300330033000000,0x32323232fafafafa,0x3333330033333300,0xfafafafaf0f0f0f0,0xcccccccc88888888,0xa0a0a0a0a0a0a0a,0xcccccc00cccccc,0xbbbbbbbbbbbbaaaa,0xff330000ff330000,0xdddddddd00000000,0x3333ffff00000000,0x33003300ff00ff00,0xff000000ff00,0xf000f000f000f000,0xaaaa0000aaaa0000,0x88ff888888ff8888,0xff00000000000000,0xbb00bb00bb00aa00,0xffff0000cccc0000,0x3300000033000000,0x33000000330000,0x888888888888aaaa,0xddccddccddccddcc,0xddddddddcccccccc,0x55ff44cc55ff44cc,0x55ff000055ff0000,0xffffffff33330000,0xff33ff3300000000,0xffffaaaa00000000,0xf050f050f050f050,0xff44ff44ff44ff44,0xc8c8c8c8c8c8c8c8,0xfbfbfafafafafafa,0x88ff88ff88888888,0xbb33aa00aa00aa00,0xcc00ff00cc00ff00,0xf0faf0faf0faf0fa,0x44ff44ff00000000,0x7777777744444444,0xfafa0000fafafafa,0xfa00fafafa00fafa,0xccffccccffffcccc,0xff00ff00ff0000,0x3322332233223322,0xfafaf0f0fafaf0f0,0x3333222233332222,0xaa00aa00ff00ff00,0x1111111100000000,0xf0f0fcfcf0f0fcfc,0xff00ff00,0x4c4c4c4c4c4c4c4c,0xcccc3333ffff0000,0xffff000005050000,0xbbbbbbbb00000000,0xffccffcc00000000,0xf0f00000f0f0,0xffff050500000000,0xccfeccfeccfeccfe,0xcccccccccccc0000,0x5555ffff00000000,0xcccccccccc00cc00,0xc0c0c0c0c0c0c0c,0xa000a000a000a0,0x44ff000055ff0000,0x33000000ffff0000,0xccff0000ffff0000,0xff330000ff000000,0xffccffccffffffcc,0xcdcd0000ffff0000,0x7777777777770000,0xbbbbbbbb88888888,0x3232fafa0000fafa,0x55ff55ff55ff0000,0x33ff000000000000,0xfa32fa32fa32fa32,0xc8fac8fac8fac8fa,0xff33ff33cc00cc00,0xffffcc00cc00cc00,0x7777000077770000,0x33330000,0xee00ee00ee00ee00,0xff00ff00ff000000,0x55550000ffff0000,0x3333cccc3333cccc,0x33333333cccccccc,0xfff0fff0fff0fff0,0xf030f030f030f030,0xcc00cccccc00cccc,0xf0f05050f0f05050,0x44cc44cc55ff44cc,0xcdcdffff00000000,0x7777444444444444,0x3300000033330000,0xffcccccccccccccc,0x7733773355005500,0x7700770055005500,0x3737050500000000,0x3737000005050000,0xff33ff00ff33ff00,0xffffff0000000000,0xffcc0000ffcc0000,0xccccccccffccffcc,0xcceecceecceeccee,0xffff333300000000,0xaaaaffff00000000,0xaaaa0000ffff0000,0x7070707070707070,0xaa00bb33aa00aa00,0xfafa3232fafa0000,0xfafa000000000000,0x3232000000000000,0x3333330000000000,0x88888888aaaa8888,0xff33cc00cc00cc00,0xfac8fac8fac8fac8,0x4444444455554444,0xfeccfeccfeccfecc,0xff00aa00aa00aa00,0xff333333ff000000,0xcc00cc00cc00ff00,0xcc88cc88cc88cc88,0xf0f0fafaf0f0fafa,0x3333333333000000,0x2222222200000000,0x2a2a2a2a2a2a2a2a,0xfeccfefefeccfefe,0xfeccfeccfefefefe,0xfffaff0000fafa,0xbbffbbffaaaaaaaa,0x3232323200003232,0xbbbbbbbbbbbb0000,0x330000ffff0000,0xcc00cc00ffffcc00,0x33cc33cc33cc33cc,0xcc000000ffff0000,0xcccc000000000000,0xddffddffcccccccc,0xddffccccddffcccc,0x8888cccc8888cccc,0xaa00ff00aa00ff00,0xf0f0f0f0fafafafa,0xffffcc00ffffcc00,0xffffcccc33330000,0xaaaaaaaa,0xcccccccccccc,0xff00ff00ff00,0xf070f070f070f070,0xccffccccddffcccc,0x3232fafafafa,0x88ff888888888888,0xbb33bb33bb33aa00,0x44ff55ff00000000,0xbb00bb00aa00bb00,0x6666666666666666,0x3300ffff00000000,0xff00cc00ffffcccc,0x55ff55ff44cc44cc,0xffffff00cccccc,0xff00ffffcc00cccc,0xccffffffcccccccc,0xffccffffcccccccc,0x7733550077335500,0x3737373700000000,0xcc33cc33cc00cc00,0x8888bbbb8888aaaa,0x32320000fafa0000,0x8888bbbbaaaaaaaa,0x5ff000005ff0000,0xff33cc00ff33cc00,0xf0f03030f0f0000,0x33ff33ff33ff0000,0xff00cc00ff00ff00,0xccccffccccccffcc,0xff33ff33ff33ff00,0xeecceecceecceecc,0xff00aa00ff00aa,0xdd55dd55cc00cc00,0x5555555555550000,0xff00cc00cc00cc,0xffff3333cccc0000,0xf8f8fafaf8f8fafa,0xcc00cc00cccccccc,0xdddd0000dddd0000,0xffff555500000000,0x3300ff003300ff00,0xccc0ccc0ccc0ccc,0xecececececececec,0xa0aaaaa0a0aaaaa,0xf0f00000f0f00000,0x88008800880088,0xff000000fffa0000,0xff00fffafffafffa,0xbb33aa0000000000,0x7700770077005500,0x3333000001010000,0xff00ff33ff00ff00,0x5ff000005050000,0xfafafa0000fafa,0x22ff222222ff2222,0x33ffff00000000,0xff00ccffffcccc,0x33000033330000,0x3737000037370000,0x32fa32fa00000000,0x44ff000044ff0000,0xcc33cc33ff00ff00,0xcdffcdffcccccccc,0xf8f8fafafafafafa,0x88880000ffff0000,0xffff0000ff000000,0x1111111111110000,0x2222222222220000,0x33ff00000000,0x3333000033000000,0xaa000000ffff0000,0xaa00aa00ffffaa00,0x3333222200000000,0xccffccffcc00cc00,0xfffffcfcf0f0f0f0,0xf8f8f8f8fafafafa,0xff00cc00ff000000,0xff00cc00ff0000,0xaaaaaaaaaaaa,0xbbbb0000bbbb0000,0xff00ff00aa00aa,0xf0f0f0f0f0f0000,0xffccffccff00ff00,0xcc00cccccccccc,0x3030303030303030,0xf000f000f000f00,0xaaa0aaa0aaa0aaa,0xf0c0f0c0f0c0f0c,0xf000f0f0f000f0f0,0xf0f0f000f0f0f0,0xff550000ff550000,0xfff0ff50fff0ff50,0xff0cff0cff0cff0c,0xccccfefefafafafa,0xfa32fa32fa00fa00,0x3333fbfb0000fafa,0xccccfefe00000000,0xcccc040404040404,0xfa00fa00fa0000,0xff00050005000500,0xbb330000aa000000,0xaa33bb33aa00aa00,0x55cc44cc55ff44cc,0xc800fafafafafafa,0xc800c800fafafafa,0xbb00bbbbaa00aaaa,0x5544444455554444,0x537053700000000,0x32003200fafafafa,0x44ff55ff44ff0000,0x5ff000000000000,0x7272727272727272,0x32320000fafafafa,0xbb00bb0088008800,0x8888bbbb88888888,0xfac8fac8fafafafa,0x7777770077777700,0xfa000000fafa0000,0xcdcdccccffffcccc,0x5ff050500000000,0x44ff44ff44444444,0x44ff444444ff4444,0x3200320032323232,0xcc00fefacc00fefa,0x88888888bbbbaaaa,0x133013300000000,0xf8f8f8f8f8f8fafa,0x7777000000000000,0xfafac8c8fafac8c8,0xbbbb8888bbbb8888,0xfafafafac8c8c8c8,0xcc00ffff00000000,0x3232fafa3232fafa,0x33ff000000ff0000,0x3333003300000000,0x33ff333300ff0000,0xfafafa00fafafa,0xfa00fafafafafa,0x3300330000003300,0x1133113300000000,0x55ff000000000000,0xff55ff00000000,0x3333111100000000,0x7777333355550000,0xdd55cc00dd55cc00,0xff000055ff0000,0x7777555533330000,0x33ff33ff00cc00cc,0xcc00cc00ff00cc00,0x7777555500000000,0xf2f2f2f2f0f0f0f0,0xff33333300000000,0xffffffffff000000,0xffff00ff00000000,0xff55ff5500000000,0xff005500ff005500,0x2222333300000000,0x55005500ff00ff00,0x88888888cccccccc,0xcc00cc0000000000,0xff000000ff00ff00,0xff003300ff003300,0x30f030f030f030f0,0xc4c4c4c4c4c4c4c4,0x22aa22aa22aa22aa,0xaaa0aaa0aaa0aaa0,0xaa0aaa0aaa0aaa0a,0xa2a0a2a0a2a0a2a,0xf0c0f0c0f0c0f0c0,0xa000a000a000a,0x5050505050505050,0xff0affaaff0affaa,0xff4cff4cff4cff4c,0xa0a0a000a0a0a0,0xaa22aa22aa22aa22,0x4444cccc4444cccc,0xa0a00000a0a0,0xff00fafafafafafa,0x3300333233323332,0x88fa88fa88fa88fa,0xbb33bb33bb330000,0xff0000fafffafa,0x3333fafa0000fafa,0x3232000032323232,0x7777444400000000,0xfa0000fafafafa,0x55ff44cc00000000,0xfafafa00000000,0x3200323232003232,0xc800fafac800fafa,0xfa00fa00fa000000,0xff33000000000000,0xfb33fa00fb33fa00,0xc8c8fafa0000fafa,0xcdffcccccdffcccc,0xfa000000ffff0000,0xff00aa00ffffaaaa,0xff00ffffaa00aaaa,0x3333cccc0000cccc,0x99999999aaaaaaaa,0xfefeccccfefecccc,0xfa000000fa0000,0xfefefefecccccccc,0xfa00fa00000000,0xfafafa00fafafa00,0x22220000ffff0000,0xffff444444444444,0xfafa3232fafa3232,0xcc00ffffcc00cc00,0xfa32fa3200000000,0xcc0000ffff0000,0xff33ff33ff330000,0x3333000000330000,0xcccccc00ffffff00,0x3333ff330000ff00,0xbb33bb3300000000,0x33bb33bb00aa00aa,0x33ff22aa33ff22aa,0xff55ff00cc44cc,0xcccceeeecccceeee,0xffffcc0000000000,0xccffcc00ccffcc00,0xffffffffcc00cc00,0xffccccccff000000,0xff33ff00000000,0xcc00cc00ff00cc,0xff33ff00cc00cc,0xbbbbaaaa00000000,0xaa00aaaaaaaaaaaa,0xffff000033330000,0xaaffaaff00000000,0x5500ff005500ff00,0xffff0000aaaa0000,0x3333000022220000,0xff00ff0055005500,0xcc000000cc000000,0xffccffcc33003300,0xff00ff000000ff00,0xcccccccc0000cccc,0xff00ff0033003300,0xaaaa000000000000,0xffffff00ff00ff00,0xcc0ccc0ccc0ccc0c,0x5f4c5f4c5f4c5f4c,0xff0aff0aff0aff0a,0xffa0ffa0ffa0ffa0,0xff70ff70ff70ff70,0xfff0ff00fff0ff00,0xb030b030b030b030,0xa00aa000a00aa,0xa8a0a8a0a8a0a8a,0xaaaaaa00aaaaaa,0xf0303030f0303030,0x8080808080808080,0xc000c000c000c0,0xffccff00ffccff00,0xff50ff50ff50ff50,0xaa000000aa,0xaaaa0a0aaaaa0a0a,0x8833883388008800,0x44cc54fe54fe54fe,0x40c8fafa50fafafa,0xbb88bbbb88888888,0x133010100000000,0xfeccccccfefecccc,0xfeccfefe00000000,0x7744444477774444,0x88bb88bb88bb8888,0x7744774477777744,0x7744774477444444,0xffcc050405040504,0xccfffeff0000fafa,0x3300fbfafbfafbfa,0xbb00aa00bb33aa00,0xc8fffaffc8c8fafa,0x3700050005000500,0x33bb330000aa00,0xbb00bb33aa00aa00,0xccfffeffccccfefe,0x33323300003232,0xffcccdcccdcccdcc,0xbb00bbffaa00aaaa,0x7744774477445544,0x88bb88bb88bb88aa,0x7744774477557744,0xbb33aa00bb00aa00,0xbb00aa00ffffaa00,0xbb33bb00aa00aa00,0xffccbb00ffffaa00,0xc8c83232fafa0000,0xaa00bb00aa00bb00,0xffccffccffcceecc,0x88bb88bb88bbaaaa,0x7733773377007700,0xbb008800bb008800,0x88888888bbbb8888,0xccccfefe0000fafa,0x7777000044440000,0x88bb88bb88888888,0xcdcdffffcccccccc,0xffccfffeffccfffe,0xffccffccfffefffe,0xfa00fafafafafafa,0x7272727272720000,0xbb00ffff00000000,0xbb000000ffff0000,0x44ff44cc44ff44cc,0x44ff44ff44cc44cc,0x44ff44ff44ff0000,0x44ff44ff44ff4444,0xba32ba32aa00aa00,0xbb330000aa00,0xff00fffa0000fafa,0xff000000fffafafa,0x55ff44cc44cc44cc,0x44cc55ff44cc44cc,0x7733773377330000,0x7733773377335500,0xccfeccfecccccccc,0xccfeccccccfecccc,0x32fa32fa32fa0000,0xcc00cc00fefafefa,0xcc00fefafefafefa,0x5ff05ff05ff0000,0xfa32fa32fa320000,0xc8fafafafafafa,0xccfafefafefafe,0x3200fafa3200fafa,0x88bb88bb88aa88aa,0x8888aaaabbbbaaaa,0xffffaa00ffffaa00,0xcc33ff00cc33ff00,0xccccffff33330000,0xc8c8fafa00000000,0xcccccccc33330000,0xcccc3333cccc0000,0xffffffffaa00aa00,0xffcc3300ffff0000,0xff33cc00ff00ff00,0xfb33fb33fa00fa00,0x133013301330000,0x7700770055007700,0xbb00aa00bb00bb00,0xddffcccc00000000,0xccff88aa88aa88aa,0xffcceeccffffeeee,0xffccccccffff0000,0x33ff22aa22aa22aa,0xccffcc00cc00cc00,0x33330000cccccccc,0x999999999999aaaa,0xcc33cc33cc33ff00,0xffff7777ffff0000,0x777700000000,0x7777777777007700,0xfafafafafa00fa00,0xffff888888888888,0x11ff11ff00000000,0xdddddd00dddddd00,0x22ff22ff22222222,0xffffbb00ffffbb00,0xffffffffbb00bb00,0x4444ffff00000000,0xbbbbbb00bbbbbb00,0xbbbbbbbbbb00bb00,0xff444444ff444444,0xaaff88ccaaff88cc,0xaaffaaff88cc88cc,0xaaffaaffaaff0000,0x3737000000000000,0xcdcd0000cdcd0000,0xcdcdcdcd00000000,0x3232323232003200,0xbbffaaaabbffaaaa,0xccffff00000000,0xcc00ccffff00cc,0xccffff00cc00cc,0x3232fafa00000000,0x7700550077005500,0xff00ff00ff33ff00,0xff00ff00cc00ff00,0xff33ff0033330000,0xccccffffcc00ff00,0x33330000ff33ff00,0x33ff00ff33330000,0xccccffffcccc0000,0xbbbbbbbbbbaabbaa,0x8888888888aa88aa,0xc8c8c8c8c8c8fafa,0x8888aaaa88888888,0x4444555544444444,0x1133113311330000,0xffff55ffffff0000,0x55ff00000000,0x33bb33bb00000000,0xaa0000ffff0000,0xddcc5500ddcc5500,0xccff88aaccff88aa,0x3333222233002200,0xff33bb33ff00aa00,0x33113300000000,0xccffddffcccccccc,0xcc44cc00cc44cc,0x3333333333002200,0x2222333322003300,0x7755330077553300,0x33ff33ff22aa22aa,0xff00ff33ff00ff22,0x3333330022222200,0x3300333322002222,0xcc00cc00dd00dd00,0x7755775533003300,0xdddd5555cccc0000,0xff555555ff000000,0x55ff555500ff0000,0xffff33ffffff0000,0x33cc00cc33cc00cc,0xffcccccc00000000,0xffffffffffcccccc,0xcccccc00000000,0x33cc33cc00cc00cc,0xcccccc0000cccc,0xccffffff00000000,0xff00cc00000000,0xbb00aa00ff00aa00,0xccffcccc00ff0000,0x3333330033330000,0xdddd0000ffff0000,0xee00ee00ff00ff00,0x7777000055550000,0xff003300ff000000,0xf0f0fafafafafafa,0x5555505050505050,0x3333cccccccccccc,0x3333330033003300,0xf2f2f2f2f2f2f0f0,0xdd00dd00dd00ff00,0xbb00bb00bb00aa,0xeeeeeeeeffffeeee,0x2222222200002222,0xffff000000ff0000,0xffaa0000ffaa0000,0xffaaffaa00000000,0x3311331100000000,0x2233223300000000,0xaaff0000aaff0000,0xeeeecccceeeecccc,0x1111333300000000,0xbbbb3333aaaa0000,0xcccc8888cccc8888,0xcccc8888ffffaaaa,0xffcceeccffcceecc,0xcccc4444cccc4444,0x3333bbbb0000aaaa,0xeeeeeeeecccccccc,0x44444444cccccccc,0xddddccccffffcccc,0xbbbbaaaa33330000,0x3333000077770000,0x333300002222,0xcccc0000dddd0000,0xffccffcceecceecc,0xcccccccceeeeeeee,0xcccccccc44444444,0x2222000033330000,0x33ff0000ffff0000,0xaaaaaaaaaaaa0000,0xffff3300ffff3300,0xffffffff33003300,0x3333ffff0000cccc,0x2222000022220000,0x1111000011110000,0xcccccccc00cc00cc,0xbbbbaaaaffffaaaa,0xff000033ff0000,0xcccccc00cccccc00,0xcccc00cccccc00cc,0xcccc0000cccccccc,0x3333000033ff0000,0x333300003300,0xcccc0000ccff0000,0x5555000000000000,0xffccffccffcccccc,0x3f003f003f003f00,0x3000300030003000,0xcf00cf00cf00cf00,0xc0f0c0f0c0f0c0f0,0xfcccfcccfcccfccc,0xc444c444c444c444,0x222a222a222a222a,0xccc0ccc0ccc0ccc0,0xa0aaa0aaa0aaa0aa,0xc0ccc0ccc0ccc0cc,0xec00ec00ec00ec,0xfc00fc00fc00fc,0xff30ff30ff30ff30,0xaa88aa88aa88aa88,0xfcfcfcfcfcfcfcfc,0xafaaafaaafaaafaa,0xff707070ff707070,0xffa000a0ffa000a0,0x4ccc4ccc4ccc4ccc,0x4c4ccccc4c4ccccc,0x20a020a020a020a0,0xa020a020a020a020,0x2020a0a02020a0a0,0xa000a0a0a000a0a0,0x30b030b030b030b0,0xc8c0c8c0c8c0c8c,0xccee00aaccee00aa,0x2200aa002200aa,0xf0fa00aaf0fa00aa,0xb0b03030b0b03030,0xff44ffccff44ffcc,0xf0fc00ccf0fc00cc,0x888088808880888,0xaa2aaa2aaa2aaa2a,0xff0cffccff0cffcc,0xf0505050f0505050,0x50f0505050f05050,0x30f0303030f03030,0xff88ff88ff88ff88,0xa000a000a000a000,0xa0a00000a0a00000,0x50f050f050f050f0,0xaa000000aa0000,0x5050f0f05050f0f0,0xffaaff00ffaaff00,0xffc0ffc0ffc0ffc0,0x2222aaaa2222aaaa,0x3030f0f03030f0f0,0xc0ccccc0c0ccccc,0xaa00aaaaaa00aaaa,0xf0f04040f0f04040,0xffff4c4cffff4c4c,0xcc4ccc4ccc4ccc4c,0xf0f0f050f0f0f050,0xa200a200a200a2,0xaa000a00aa000a,0xc0caeae0c0caeae,0xb0b0b0b0b0b0b0b0,0x8c8c8c8c8c8c8c8c,0xa2a2a2a2a2a2a2a2,0x8888babafafafafa,0x7744777677447776,0x7744774477767776,0x7644767676447676,0x8dff8d8d88888888,0x7644764476767676,0x7700777277727772,0xfa00ffffffff0000,0x88887777ffff0000,0x8888ffffffff0000,0x88fa888888fa8888,0x88fa88fa88888888,0x9999999999998888,0x6666666666664444,0xba32aa00ba32aa00,0xcdffcdcd00000000,0x32323200003232,0x32fa32fa000032fa,0x37ff050500000000,0x32fafafa0000fafa,0x33ff010500000000,0xfa32fa32c800c800,0xfe32fe32cc00cc00,0xcd05cc00ffffcc00,0x537053705370000,0xfac8fac8fffffac8,0xfac8fac8fac80000,0xfa32fa320000fa32,0xff37050500000000,0xff33050100000000,0xfa32fafa0000fafa,0xcdff050500000000,0xc8fafafa0000fafa,0xc8fac8fac8fa0000,0xc800fa00fa00fa00,0xfb33fa00fa00fa00,0xfb33fa0000000000,0xc8fafafac8c8fafa,0xfeccfa00fffffa00,0x32fa323200fa0000,0xc8fac8c8fafafafa,0xfeccfeccfffffecc,0xcdffcccc00000000,0xcdffcccccccccccc,0xfeccccccffffcccc,0x3200320033333200,0x3301330133010000,0xfeccfefecccccccc,0xcdffcdcdcccccccc,0xfac8fafac8c8c8c8,0xccfeccccfefefefe,0xcdffcccccdcdcccc,0xfac8c8c8fafac8c8,0xccfefefeccccfefe,0xccccfafafafafafa,0x33330000fbfb0000,0xc8fac8fac8fafafa,0xfa32fa32fa32fa00,0xfac8fac8fac8fafa,0x32fa32fa32fa00fa,0xfeccfeccfecccccc,0xccfeccfeccfecccc,0xaa0055ffffff0000,0xaa00ffffffff0000,0xfbf3faf0faf0faf0,0xc8c8fafaf0f0f0f0,0xcc0033ffffff0000,0xcc33cc00ff33cc00,0x33ff33ff33cc00cc,0xcc33cc33cc33cc00,0x33cc33cc33ff33cc,0x33cc33cc33cc00cc,0xf8f8fafaf8f80000,0x99990000aaaa0000,0xc0c03030f0f0000,0xff33aa00aa00aa00,0x6666666655556666,0x33cc33cc00ff33cc,0x7777333377770000,0xff00ff77ff00ff00,0x7777770000000000,0x88888800ffffff00,0x77ff777700ff0000,0x7700777700000000,0x8888bbbb00000000,0xff888888ffff8888,0x707070707070000,0x11ff11ff11ff0000,0xee00ee00ffffee00,0xf2f2f2f2f2f2,0xf2f2f2f2f2f20000,0x3333111133330000,0xff00dd00ff0000,0x22222200ffffff00,0xddffdddd00ff0000,0xdd11dd11dd00dd00,0xdddd1111dddd0000,0xff44cc44ff44cc44,0xff44ff44cc44cc44,0xff44ff44ff440000,0xbbbbbb00000000,0xbb00bbbb00000000,0x44ff4444ffff4444,0xff444444ffff4444,0xff44ff44ff444444,0xc8c8ffff00000000,0xc8c80000ffff0000,0x3737373737370000,0xc8c8c8c8ffffc8c8,0xc8c8ffffc8c8c8c8,0xff00ff32ff00ff32,0x3232ffff00000000,0xff32ff32ff00ff00,0x32003200000000,0xff00ff00ff32ff32,0x32320000ffff0000,0x3232320032323200,0x32fa000032fa0000,0x537000005370000,0xfa320000fa320000,0xc8fafa00c8fafa,0xc800c8fafafafa,0xccfafe00ccfafe,0xcc00ccfafefafe,0xc8fac8fa00000000,0xc8c80000fafafafa,0xcccc0000fefefafa,0x5ff04cc05ff04cc,0xffc8fffaffc8fffa,0xfa32fa00fa32fa00,0xfac8fafafac8fafa,0x133000001330000,0x33330000fbfbfafa,0x32320000fafa,0x5ff05ff04cc04cc,0xffc8ffc8fffafffa,0xc8c80000fafa0000,0xfa00ffff00000000,0xfa00fa00fffffa00,0xfa00fffffa00fa00,0xfaffff00000000,0xfa0000ffff0000,0x3737ffff00000000,0x5ffffff00000000,0xfa0000fafa0000,0x37370000ffff0000,0x5ff0000ffff0000,0xfa00fafa00000000,0xcccc0000fefe0000,0xfa000000fafafafa,0xfa00fafa0000fafa,0x3232fafafafafafa,0xfafafafafafafa,0xc8c8c8c8c8c80000,0xc8c8c8c8fafac8c8,0xc8c8fafac8c8c8c8,0xeecceeccffffeecc,0x44cc44ccffff44cc,0xdd00cc00dd00cc00,0x2200333300000000,0xddffcccccccccccc,0x77ff333355ff0000,0xdd00dd00cc00cc00,0xeeccccccffffcccc,0xaa008800ffffcccc,0x77ff55ff33330000,0x44cc55ff00000000,0xaa00bb3300000000,0xeeccaa00ffffaa00,0x3333220022002200,0xddffddffddffcccc,0x50f050f050f0000,0x2200220033332200,0x2200333322002200,0x3377337733770000,0xcc88cc88ffffcc88,0xccddccccffffcccc,0x3322332233220000,0xcc88cc88cc88ffaa,0x33bb33bb33bb0000,0xcc44cc44ffffcc44,0x22333300000000,0xff773333ff550000,0xcceeccccffffcccc,0xaa33bb00000000,0x33bb33bb33bb00aa,0x3311331133110000,0x88cc88ccffff88cc,0xddccccccffffcccc,0x7733550000000000,0x2233223322330000,0x33ff22aa00000000,0xcc008800ffffaaaa,0x33557700000000,0xff33aa2200000000,0x33002200ffffaaaa,0xff00ff00ff33ff22,0x3300220033332222,0xff00ff55cc00cc44,0xff00aa33ff22aa,0xff00aa00ff33aa22,0xff33bb3300000000,0xcccccccccc008800,0xff00ff00dd00cc,0xddffccffddddcccc,0x8888ccccffffcccc,0xddffccffcccccccc,0x22aa33ff00000000,0x77ff33ff55550000,0xddffccff55550000,0x77773333ffff0000,0xff33ff00aa22aa,0xff00ff33aa00aa22,0xff00cc55ff44cc,0xff00cc00ff55cc44,0xff00cc00ff008800,0xff00cc00ff0088,0xff00cc00ff00dd00,0x3333330033332200,0xff00dd00ff00cc,0x2222220033333300,0xddffddddccffcccc,0xddffccccccffcccc,0x55ff44cc00ff00cc,0xbb33aa00ff33ff00,0x77ff555533ff0000,0xff775555ff330000,0xddff5555ccff0000,0x77775555ffff0000,0x1133111100330000,0xff333333cc000000,0xff00cc00ffffcc00,0xfffffcf0f0f0f0f0,0x3300000033ff0000,0x33ff333333ff0000,0xff00ffffcc00cc00,0x330033ff00000000,0xbbffaaaaaaaaaaaa,0xf3fff0f0f0f0f0f0,0xf0f030f0f0f0000,0xcc33ff00000000,0xff33cc0000000000,0xcc33cc00cc33cc00,0xdd11dd11cc00cc00,0x3333cccc00000000,0xffffffff3333cccc,0x3333cccc,0xcccc333300000000,0xdddd1111cccc0000,0xffcc3300cccc0000,0xff00ff33cc00cc00,0xff00cc33ff00cc,0xff00cc00ff33cc00,0xff33ff33ff00cc00,0xaa00aa22aaaaaaaa,0xcccc3333cccc,0x9999aaaa9999aaaa,0xf8f8fafaf0f0f0f0,0xbb00aa00ff00ff00,0xbb00aa00ff00aa,0x33330000cccc0000,0xffff3333ffffcccc,0x33330000cccc,0xcccc000033330000,0xccffccccffff0000,0x3333cccccccc,0xdddd1111ffff0000,0xf2f2fafaf0f0fafa,0x33ff3333ffff0000,0xff333333ffff0000,0xccccccffffcccc,0xf0fcfcfcf0f0f0f0,0xcc00ccccffffcccc,0xfaf0fafaf0f0f0f0,0xfcf0fcfcf0f0f0f0,0xfcf0fcfcf0f0fcfc,0xf2f2f2f2f2f0f2f0,0xf8f8f8f8f8faf8fa,0xf0f03030f0f0300,0xf0fafafaf0f0fafa,0xf0fcfcfcf0f0fcfc,0x5555aaaaaaaaaaaa,0xffcceecceecceecc,0xcc44cc44cc44cc,0xffff00ff00ff00,0xee00ee00ee00ff00,0xf8f8f8f8fafaf8f8,0xf2f2f2f2f0f0f2f2,0xff44ff44ff55ff44,0xf8f8fafaf8f8f8f8,0x88ff000088ff0000,0x88ff88ff00000000,0x8888ffff00000000,0xff77ff77ff00ff00,0x77007700000000,0x88888888ffff8888,0x8888ffff88888888,0x11ff000011ff0000,0x1111ffff00000000,0x11110000ffff0000,0x22ff000022ff0000,0x22ff22ff00000000,0xdddd000000000000,0x2222ffff00000000,0xffffddddffff0000,0xdddddddddd00dd00,0xffff222222222222,0xdddddddddddd0000,0x22222222ffff2222,0x2222ffff22222222,0xbbbb000000000000,0xbb00bb0000000000,0xbb00bb00000000,0x44440000ffff0000,0x4444ff444444ff44,0xff44ff4444444444,0x44444444ff44ff44,0x44444444ffff4444,0x4444ffff44444444,0x323200003232,0x32323232,0xfafafafa32323232,0xff050000ff050000,0xff05ff0500000000,0xc8c80000c8c80000,0xfa000000fa000000,0xc8c8c8c800000000,0xfa00fa0000000000,0xfafa00fafafa00fa,0xfafafafa00fa00fa,0x1133000011330000,0xbb330000bb330000,0xaa00ffff00000000,0xffffaa00aa00aa00,0xaa00ffffaa00aa00,0x3377000033770000,0x3377337700000000,0xccdd0000ccdd0000,0xccddccdd00000000,0x3322332200000000,0xcc88cc88ffaaffaa,0xffeeccccffeecccc,0x55ffff00000000,0xffeeffeecccccccc,0x550000ffff0000,0x3311000033110000,0x33bb000033bb0000,0xffddccccffddcccc,0xff55000000000000,0xaaffff00000000,0xffddffddcccccccc,0xff55cc44ff55cc44,0x33bb00aa33bb00aa,0xff55ff55cc44cc44,0xffff00aa00aa00aa,0xff55ff55ff550000,0xaa00aaffff00aa,0xaaffff00aa00aa,0xddcc0000ddcc0000,0x2233000022330000,0xddccddcc00000000,0x7733000077330000,0x7733773300000000,0xeeffcccceeffcccc,0xaaff000000000000,0x5500ffff00000000,0xeeffeeffcccccccc,0x55000000ffff0000,0x5500ddcc5500ddcc,0xddccddcc55005500,0x55005500ddccddcc,0xffff550055005500,0x55005500ffff5500,0x5500ffff55005500,0xbbbb333300000000,0xddccffccddccffcc,0xaaff00ff00000000,0xddddffffcccccccc,0x5544ffcc5544ffcc,0x5555ffff4444cccc,0x5555ffff5500ff00,0xaaff00ffaaaa0000,0xffccaa88ffccaa88,0xff33aa22ff33aa22,0x3333777700000000,0x33332222,0xccccdddd00000000,0x33332222ffffaaaa,0xffffaaaacccc8888,0xffffaaaa33332222,0xffffffffff00aa00,0xff00aaffffaaaa,0xffffaaaaff00aa00,0xffffaaaa00ff00aa,0xcccc888800000000,0xffffeeeecccccccc,0xff00aa0000000000,0xff00aa00000000,0x3333bbbb00000000,0xffccddccffccddcc,0xffaaff00000000,0xffffddddcccccccc,0xff005500000000,0xffcc5544ffcc5544,0xffff5555cccc4444,0xffff5555ff005500,0xffaaff0000aaaa,0xddddcccc00000000,0xffffffffddddcccc,0x7777333300000000,0xeeccffcceeccffcc,0x55ff00ff00000000,0x8888cccc00000000,0xeeeeffffcccccccc,0xaa88ffccaa88ffcc,0x55dd00cc55dd00cc,0xddddcccc55550000,0xaaaaffff8888cccc,0x55550000ddddcccc,0xff55ff0055550000,0xaaaaffffaa00ff00,0x55550000ff55ff00,0x55ff00ff55550000,0x1111000033330000,0xbbbb000033330000,0xddccddccffccffcc,0xaaff000000ff0000,0x55445544ffccffcc,0x55554444ffffcccc,0x55555500ffffff00,0xaaffaaaa00ff0000,0xffccffccaa88aa88,0xff33ff33aa22aa22,0xccffccff88aa88aa,0x3333ffff2222aaaa,0xffffccccaaaa8888,0xffff3333aaaa2222,0xccccffff8888aaaa,0xffccffccff88ff88,0x3300330077007700,0xffffccccffff8888,0x3300330022002200,0xff33ff33ff22ff22,0x33003300220022,0xffff3333ffff2222,0xffffff00aaaaaa,0xffffff00aaaaaa00,0xffff00ffaaaa00aa,0xcc00cc44cc44cc,0xffffff00ffffaa00,0xffffcccceeeecccc,0x3333000011110000,0x33330000bbbb0000,0xffccffccddccddcc,0xff0000aaff0000,0xffffccccddddcccc,0xffccffcc55445544,0xffffcccc55554444,0x33330000bbbbaaaa,0xffffff0055555500,0xff0000aaffaaaa,0xdddd0000cccc0000,0xffffddddffffcccc,0x7777000033330000,0xeecceeccffccffcc,0x55ff000000ff0000,0xeeeeccccffffcccc,0xaa88aa88ffccffcc,0x55dd55dd00cc00cc,0xaaaa8888ffffcccc,0x5555dddd0000cccc,0xaaaaaa00ffffff00,0x5555ff550000ff00,0x33ffffff00000000,0xffff0000cc000000,0x1155115500000000,0x33ff00cc33ff00cc,0x3300ffcc3300ffcc,0xffcc3300ffcc3300,0x33003300ffccffcc,0xffcc000000000000,0xffccffccffcc,0xffccffccffcc0000,0xffccffcc0000ffcc,0xffcc0000ffccffcc,0xffbbaaaaffbbaaaa,0x5511551100000000,0xffcc00ccffcc00cc,0xffccffcc00cc00cc,0xffff00cc00cc00cc,0xffff330000000000,0xccff000000000000,0xffff000033000000,0xffffccffffff0000,0xffff330033003300,0xccffccffccff0000,0x33003300ffff3300,0x3300ffff33003300,0xccff00ff00000000,0xff00ff00cc000000,0xff00ff00cc0000,0x1111555500000000,0xffccff00cccc0000,0x3333ffff3300ff00,0xcccc0000ffccff00,0xccff00ffcccc0000,0x33330000ffffcccc,0xffffffffff00cc00,0xffffccccff00cc00,0xffffcccc00ff00cc,0xff00cc0000000000,0xffccff00000000,0xff00330000000000,0xff003300000000,0xff00ffcc0000cccc,0xffff3333ff003300,0xccccff00ffcc,0xffccff0000cccc,0xf2f2f0f0f2f2f0f0,0xbb00aa00bb00aa,0x33ff00ff00000000,0x8888aaaa00000000,0x4444555500000000,0xccff000000ff0000,0x1111000055550000,0x33000000ff000000,0xff33ff00ffffff00,0x33000000ff0000,0xcc00ff000000ff00,0x33333300ffffff00,0xccccffcc0000ff00,0xffffff00cccccc00,0xffff00ffcccc00cc,0xffffff00ffffcc00,0xff0000ccff0000,0xff000000ffcccccc,0xffffff0033333300,0xff00ccccffcc,0xff0000ccffcccc,0xdd00dd00ff00ff00,0xbb00bb00aa00aa,0xbbbb0000aaaa0000,0xeeee0000ffff0000,0x3300000000000000,0xcc000000ff000000,0xcc00ff00ff00ff00,0x3300ff000000ff00,0xeeeeaaaaffffaaaa,0x2222aaaa0000aaaa,0xcccccccccc000000,0x55555500000000,0xffff00ffff000000,0x333333ff00000000,0x33333300,0xccccccff00000000,0xcccccc0000000000,0xffffffcccccccccc,0xccccffcc00000000,0x3333ff3300000000,0xffffccffcccccccc,0xccffcccc00000000,0xffffffffccffcccc,0x33ff333300000000,0xaa00aaaa00000000,0x5500555500000000,0xcc00cccc00000000,0xffffff0000ff0000,0xffcc0000cccc0000,0xff33000033330000,0xaaffaaaaffffaaaa,0xcc00cccc0000cccc,0xffffccccffffcc00,0x2222222222002200,0x1111111111001100,0xffff3333ffff3300,0xffffccccffcccccc,0xcccc0000ffcc0000,0xffffccccffffffcc,0x33330000ff330000,0xffffccccccffcccc,0xccff0000cccc0000,0xffffccffffffcccc,0x33ff000033330000,0xffaaaaaaffffaaaa,0xaaaaaa0000aaaa,0xfafaf0f0f0f0f0f0,0xcccc888888888888,0x3333222222222222,0xff00aa00aa00aa,0xcccceeeeeeeeeeee,0xcccc444444444444,0xff00550055005500,0xddddcccccccccccc,0x8888cccccccccccc,0xf5f5f0f0f0f0f0f0,0xfcfcf0f0f0f0f0f0,0xff00330033003300,0xcccccccccccccc,0xfff0f0f0f0f0f0f0,0xcccccc00cc00cc00,0xccccffccffccffcc,0xaaffaaaaaaaaaaaa,0xcc00cccccccccccc,0xf0fff0f0f0f0f0f0,0xffccffccffccff00,0x330033003300ff00,0xcc00cc00cccccc,0xffccffccccccffcc,0xffccccccffccffcc,0xeeee0000eeee0000,0xeeeeeeee00000000,0xffff000055550000,0xffffffffcccc0000,0xffffff00ffff0000]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (_:Nat):Nat×Nat:=(65536,65536)
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x3e3e3e3e3e3e3e3e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32]
def s1_QM:List Nat:=[1,64,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 0x1249 0x7fff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (_:Nat):Nat×Nat:=(65536,65536)
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x6e6e6e6e6e6e6e6e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,32,64]
def s2_QM:List Nat:=[1,16,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 0x1249 0x7fff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (_:Nat):Nat×Nat:=(65536,65536)
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0xacacacacacacacac
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[4,8,32,0x80]
def s3_QM:List Nat:=[1,2,16,64]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 0x1111 0xffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (_:Nat):Nat×Nat:=(65536,65536)
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 0 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T:Nat:=0x3dec3dec3dec3dec
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xaa00aa00aa00aa00,3,[1,2],false):=mkSlice (w:=9) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_1:SliceProp true s4_R s4_T (0x5050505050505050,3,[1,3],false):=mkSlice (w:=4) s4_B s0_B s0_L (by decide+kernel)
theorem s4_s_2:SliceProp true s4_R s4_T (0x3333333333333333,3,[2,3,0],false):=mkSlice (w:=0) s4_B s3_B s3_L (by decide+kernel)
theorem s4_s_3:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s4_B s1_B s1_L (by decide+kernel)
theorem s4_s_4:SliceProp true s4_R s4_T (0x5555555555555555,4,[1,3,2],false):=mkSlice (w:=0) s4_B s2_B s2_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xaa00aa00aa00aa00,3,[1,2],false),(0x5050505050505050,3,[1,3],false),(0x3333333333333333,3,[2,3,0],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x5555555555555555,4,[1,3,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s4_s_0
 · exact s4_s_1
 · exact s4_s_2
 · exact s4_s_3
 · exact s4_s_4
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def s4_QM:List Nat:=[1,2,16,0x200,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 5 5 63 10 6 64 0x41041041041041 0xfffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65537,3) else (8,3)) else (65541,2)) else (65544,1))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_4:=s4s 10 [0xebfa3e3a817722df2e,0xe2625be56c023ebfe3,0x1f1311c4ec063e6f63,0x605]
set_option maxHeartbeats 0 in
theorem s4_l_4:LevelN true s4_T 4 s4_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 5 [0]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide+kernel)
def s4_x_4:=toC16 s4_d_4
set_option maxHeartbeats 0 in
theorem s4_n_4:10=s4_d_4.length:=rfl
def s4_d_5:=s4s 7 [0xcb7c7c3b47e80f721e,0x1311f1c3e287]
set_option maxHeartbeats 0 in
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nl:=10) (nx:=s4_x_4) (s4h 12 5 [0x151667b23c]) s4_cfg s4_l_4 s4_n_4 rfl (by decide+kernel)
def s4_x_5:=toC16 s4_d_5
set_option maxHeartbeats 0 in
theorem s4_n_5:7=s4_d_5.length:=rfl
def s4_d_6:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_6:LevelN true s4_T 6 s4_d_6:=levelStep_fast (nl:=7) (nx:=s4_x_5) (s4h 4 5 [56]) s4_cfg s4_l_5 s4_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T:Nat:=0x2e2e2e2e2e2e2e2e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,32]
def s5_QM:List Nat:=[1,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 0x1111 0xffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (_:Nat):Nat×Nat:=(65536,65536)
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 0 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T:Nat:=0x2ee42ee42ee42ee4
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f,3,[3,1,0],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_4:SliceProp true s6_R s6_T (0xff00ff00ff00ff,3,[2,1,0],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xf0f0f0f0f0f0f0f,3,[3,1,0],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xff00ff00ff00ff,3,[2,1,0],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
 · exact s6_s_4
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,5,6,7,9,10,11,13],[0,1,3,4,8,12,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[4,32,64,0x80,0x200,0x400,0x800,0x2000]
def s6_QM:List Nat:=[1,2,8,16,0x100,0x1000,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 5 5 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (8,4) else (5,4)) else (65537,3)) else (65544,2)) else (bif bt v 1 then (65541,2) else (4,2)))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 6 [0x1d0e137f2c37d20f2c,0x31381231c128923607,0x6091e1]
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 5 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide+kernel)
def s6_x_3:=toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3:6=s6_d_3.length:=rfl
def s6_d_4:=s6s 21 [0x1212b37d1d0a92e12b,0x138708e860bb27131,0xac7043b4ac83c784c6,0x382289cdfc786442ec,0x32891f2e31f2e18c4e,0xf60b1f3811f1c11312,0xf1f60d1f41b1f3831,6]
set_option maxHeartbeats 0 in
theorem s6_l_4:LevelN true s6_T 4 s6_d_4:=levelStep_fast (nl:=6) (nx:=s6_x_3) (s6h 8 5 [0x185ed09d]) s6_cfg s6_l_3 s6_n_3 rfl (by decide+kernel)
def s6_x_4:=toC16 s6_d_4
set_option maxHeartbeats 0 in
theorem s6_n_4:21=s6_d_4.length:=rfl
def s6_d_5:=s6s 12 [0xe00f861f1211f0a91f,0xf8c3e287c6447c3b47,0xe11f0bb1f1c11f1311,2]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=21) (nx:=s6_x_4) (s6h 30 5 [0x94d689af1528c628c4,0x130ed5e]) s6_cfg s6_l_4 s6_n_4 rfl (by decide+kernel)
def s6_x_5:=toC16 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5:12=s6_d_5.length:=rfl
def s6_d_6:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_6:LevelN true s6_T 6 s6_d_6:=levelStep_fast (nl:=12) (nx:=s6_x_5) (s6h 6 5 [0x555]) s6_cfg s6_l_5 s6_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T:Nat:=0xee60ee60ee60ee6
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s7_B s0_B s0_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xf000f000f000f,3,[0,1],false):=mkSlice (w:=0) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf000f000f000f,3,[0,1],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,2,5,6,7,9,10,11],[0,3,4,8,12,13,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,4,32,64,0x80,0x200,0x400,0x800]
def s7_QM:List Nat:=[1,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 2 2 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (_:Nat):Nat×Nat:=(65544,65544)
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_5:=s7s 4 [0x230f8c88fc01f1211f]
set_option maxHeartbeats 0 in
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 2 [0]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide+kernel)
def s7_x_5:=toC16 s7_d_5
set_option maxHeartbeats 0 in
theorem s7_n_5:4=s7_d_5.length:=rfl
def s7_d_6:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_6:LevelN true s7_T 6 s7_d_6:=levelStep_fast (nl:=4) (nx:=s7_x_5) (s7h 2 2 [0]) s7_cfg s7_l_5 s7_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T:Nat:=0x2828282828282828
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s8_B s0_B s0_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[8,32]
def s8_QM:List Nat:=[1,2,4,16,64,0x80]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 1 63 2 6 64 65 0xfff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (_:Nat):Nat×Nat:=(65536,65536)
def s8s:=Packed.states g_in3 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [7]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:Nat:=0xe8e8e8e8e8e8e8e8
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[3,5,6,7],[0,1,2,4])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[8,32,64,0x80]
def s9_QM:List Nat:=[1,2,4,16]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 0x1111 0xffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (_:Nat):Nat×Nat:=(65536,65536)
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 0 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T:Nat:=0xae80ae80ae80ae8
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s10_B s0_B s0_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s10_B s8_B s8_L (by decide+kernel)
theorem s10_s_3:SliceProp true s10_R s10_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s10_B s5_B s5_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
 · exact s10_s_3
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[3,5,6,7,9,11],[0,1,2,4,8,10,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[8,32,64,0x80,0x200,0x800]
def s10_QM:List Nat:=[1,2,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 4 4 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65539,5) else (14,5)) else (bif bt v 4 then (13,5) else (11,5))) else (bif bt v 3 then (bif bt v 4 then (10,5) else (9,5)) else (bif bt v 4 then (8,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (31,4) else (4,4)) else (65541,3))) else (bif bt v 1 then (65544,2) else (65537,2)))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_2:=s10s 2 [0x163850bb3041d0bb21]
set_option maxHeartbeats 0 in
theorem s10_l_2:LevelN true s10_T 2 s10_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 4 [0]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide+kernel)
def s10_x_2:=toC16 s10_d_2
set_option maxHeartbeats 0 in
theorem s10_n_2:2=s10_d_2.length:=rfl
def s10_d_3:=s10s 12 [0x41d1d6111d28b1212c,0xc8b20f92960a90bb31,0x2c2421766224217700,0xbb313851e2e50bb23,0x14b0b17285d9896387,0x58e]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=2) (nx:=s10_x_2) (s10h 4 4 [0x114]) s10_cfg s10_l_2 s10_n_2 rfl (by decide+kernel)
def s10_x_3:=toC16 s10_d_3
set_option maxHeartbeats 0 in
theorem s10_n_3:12=s10_d_3.length:=rfl
def s10_d_4:=s10s 29 [0x1d28b0a92d0a91212e,0xa92d1931f4211f28b,0x85485d958e08549596,0xb44860171c48fa0f8f,0x176563822425658484,0xb804e2a23e2be3e242,0x60bb276151f6131f0b,0x4b30b969728f9c38f9,0x2e52d2c70e5a582ec9,0x18f8e085d939c08f96,28]
set_option maxHeartbeats 0 in
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nl:=12) (nx:=s10_x_3) (s10h 19 4 [0x3ee5b19e5ed64e197c]) s10_cfg s10_l_3 s10_n_3 rfl (by decide+kernel)
def s10_x_4:=toC16 s10_d_4
set_option maxHeartbeats 0 in
theorem s10_n_4:29=s10_d_4.length:=rfl
def s10_d_5:=s10s 10 [0xc8fc01f1211f0a91f,0xf8c3a5874b0f96f8fb,0xbb1f1c11]
set_option maxHeartbeats 0 in
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nl:=29) (nx:=s10_x_4) (s10h 38 4 [0x7545753cb93a59494a,0x354c9c3e4fa4f4b9a7]) s10_cfg s10_l_4 s10_n_4 rfl (by decide+kernel)
def s10_x_5:=toC16 s10_d_5
set_option maxHeartbeats 0 in
theorem s10_n_5:10=s10_d_5.length:=rfl
def s10_d_6:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_6:LevelN true s10_T 6 s10_d_6:=levelStep_fast (nl:=10) (nx:=s10_x_5) (s10h 5 4 [0x2aa]) s10_cfg s10_l_5 s10_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T:Nat:=0xbcbcbcbcbcbcbcbc
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s11_B s0_B s0_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,16,32,0x80]
def s11_QM:List Nat:=[1,2,64]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 7 5 3 8 0x1249 0x7fff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (_:Nat):Nat×Nat:=(65536,65536)
def s11s:=Packed.states g_in3 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [7]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0xacc0acc0acc0acc0
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s12_B s8_B s8_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s12_B s11_B s11_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s12_B s9_B s9_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s12_B s3_B s3_L (by decide+kernel)
theorem s12_s_4:SliceProp true s12_R s12_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s12_B s3_B s3_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
 · exact s12_s_4
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[6,7,10,11,13,15],[0,1,2,3,4,5,8,9,12,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[64,0x80,0x400,0x800,0x2000,0x8000]
def s12_QM:List Nat:=[1,2,4,8,16,32,0x100,0x200,0x1000,0x4000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 5 5 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x2891d]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 5 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
def s12_x_3:=toC16 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3:1=s12_d_3.length:=rfl
def s12_d_4:=s12s 1 [0x1311f]
set_option maxHeartbeats 0 in
theorem s12_l_4:LevelN true s12_T 4 s12_d_4:=levelStep_fast (nl:=1) (nx:=s12_x_3) (s12h 1 5 [0]) s12_cfg s12_l_3 s12_n_3 rfl (by decide+kernel)
def s12_x_4:=toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4:1=s12_d_4.length:=rfl
def s12_d_5:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nl:=1) (nx:=s12_x_4) (s12h 2 5 [6]) s12_cfg s12_l_4 s12_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T:Nat:=0xace0ace0ace0ace0
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s13_B s8_B s8_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s13_B s11_B s11_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[32,64,0x80,0x400,0x800,0x2000,0x8000]
def s13_QM:List Nat:=[1,2,4,8,16,0x100,0x200,0x1000,0x4000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 2 [0x61b1e2891d]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 4 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
def s13_x_3:=toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3:2=s13_d_3.length:=rfl
def s13_d_4:=s13s 3 [0x2e11f1311f38b1e]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=2) (nx:=s13_x_3) (s13h 1 4 [1]) s13_cfg s13_l_3 s13_n_3 rfl (by decide+kernel)
def s13_x_4:=toC16 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4:3=s13_d_4.length:=rfl
def s13_d_5:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nl:=3) (nx:=s13_x_4) (s13h 2 4 [1]) s13_cfg s13_l_4 s13_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T:Nat:=0xaea0aea0aea0aea
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
def s14_Z:List SliceD:=[]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=fun _ h=>by cases h
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide+kernel)
def s14_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s14_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (_:Nat):Nat×Nat:=(65536,65536)
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 0 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T:Nat:=0xae8ea600ae8ea60
def s15_R:List Nat:=[0,1,2,3,4]
def s15_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xf0000000f0,3,[0,1],false):=mkSlice (w:=4) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0x2222000022220000,3,[2,3],false):=mkSlice (w:=17) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0x8080808080808080,3,[3,4],false):=mkSlice (w:=7) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_3:SliceProp true s15_R s15_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s15_B s2_B s2_L (by decide+kernel)
theorem s15_s_4:SliceProp true s15_R s15_T (0xf000f000f000f0,4,[4,0,1],false):=mkSlice (w:=4) s15_B s11_B s11_L (by decide+kernel)
theorem s15_s_5:SliceProp true s15_R s15_T (0xff00ff00ff00ff,6,[4,2,0,1],false):=mkSlice (w:=0) s15_B s12_B s12_L (by decide+kernel)
theorem s15_s_6:SliceProp true s15_R s15_T (0xffff0000ffff,6,[3,2,0,1],false):=mkSlice (w:=0) s15_B s13_B s13_L (by decide+kernel)
theorem s15_s_7:SliceProp true s15_R s15_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s15_B s5_B s5_L (by decide+kernel)
theorem s15_s_8:SliceProp true s15_R s15_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s15_B s9_B s9_L (by decide+kernel)
theorem s15_s_9:SliceProp true s15_R s15_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_10:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,7,[1,3,4,2],false):=mkSlice (w:=1) s15_B s4_B s4_L (by decide+kernel)
theorem s15_s_11:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false):=mkSlice (w:=4) s15_B s7_B s7_L (by decide+kernel)
theorem s15_s_12:SliceProp true s15_R s15_T (0xcccccccccccccccc,7,[0,2,3,4],false):=mkSlice (w:=2) s15_B s6_B s6_L (by decide+kernel)
theorem s15_s_13:SliceProp true s15_R s15_T (0xaa00aa00aa00aa,3,[4,2,1],false):=mkSlice (w:=1) s15_B s3_B s3_L (by decide+kernel)
theorem s15_s_14:SliceProp true s15_R s15_T (0xffff0000ffff0000,7,[0,1,2,3],false):=mkSlice (w:=16) s15_B s10_B s10_L (by decide+kernel)
theorem s15_s_15:SliceProp true s15_R s15_T (0xcc00cc00cc00cc,3,[4,2,0],false):=mkSlice (w:=2) s15_B s3_B s3_L (by decide+kernel)
theorem s15_s_16:SliceProp true s15_R s15_T (0xcccc0000cccc,3,[3,2,0],false):=mkSlice (w:=2) s15_B s3_B s3_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xf0000000f0,3,[0,1],false),(0x2222000022220000,3,[2,3],false),(0x8080808080808080,3,[3,4],false),(0x2222222222222222,4,[2,3,4],false),(0xf000f000f000f0,4,[4,0,1],false),(0xff00ff00ff00ff,6,[4,2,0,1],false),(0xffff0000ffff,6,[3,2,0,1],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,3,4,2],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0xaa00aa00aa00aa,3,[4,2,1],false),(0xffff0000ffff0000,7,[0,1,2,3],false),(0xcc00cc00cc00cc,3,[4,2,0],false),(0xcccc0000cccc,3,[3,2,0],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
 · exact s15_s_2
 · exact s15_s_3
 · exact s15_s_4
 · exact s15_s_5
 · exact s15_s_6
 · exact s15_s_7
 · exact s15_s_8
 · exact s15_s_9
 · exact s15_s_10
 · exact s15_s_11
 · exact s15_s_12
 · exact s15_s_13
 · exact s15_s_14
 · exact s15_s_15
 · exact s15_s_16
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(10,[(3,1,3)]),(11,[(2,0,2)]),(14,[]),(6,[(3,0,2)]),(12,[(2,0,2)]),(10,[(3,1,2)]),(10,[(0,1,3)]),(14,[(2,0,3)]),(15,[]),(11,[(2,1,2)]),(10,[(0,1,2)]),(5,[(0,2,3)]),(12,[(0,1,2)]),(10,[(0,2,3)]),(12,[(0,0,2)]),(12,[(3,2,3)]),(6,[(0,2,3)]),(14,[(2,1,3)]),(10,[(2,0,1)]),(12,[(0,1,3)]),(12,[(2,1,2)]),(12,[(0,2,3)]),(10,[(0,1,2),(3,4,3)]),(14,[(0,0,2)]),(5,[(0,2,3),(3,4,1)]),(10,[(3,1,2),(0,4,3)]),(14,[(2,2,3)]),(14,[(0,0,2),(2,4,3)]),(12,[(0,0,3)]),(16,[]),(14,[(2,0,3),(3,4,2)]),(12,[(2,0,3)]),(14,[(2,0,3),(1,4,2)]),(12,[(2,0,2),(3,4,1)]),(14,[(2,2,3),(2,0,3)]),(11,[(2,0,3)]),(12,[(0,2,3),(3,4,1)]),(12,[(0,2,3),(3,4,0)]),(6,[(0,2,3),(3,4,1)]),(12,[(3,2,3),(3,4,0)]),(12,[(0,2,3),(2,0,2)]),(12,[(0,2,3),(2,0,4),(3,5,1)]),(10,[(2,0,1),(3,1,3)]),(14,[(3,1,2)]),(14,[(2,0,2)]),(14,[(2,2,3),(0,0,2)]),(12,[(3,2,3),(3,4,1)]),(12,[(0,1,3),(3,4,0)]),(14,[(2,0,3),(2,0,2)]),(10,[(0,2,3),(1,4,1)]),(12,[(0,1,2),(3,4,0)]),(10,[(3,1,2),(3,4,3)])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[5,6,9,11,13,14,15,19,21,22,23,25,27],[0,1,2,3,4,7,8,10,12,16,17,18,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[32,64,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s15_QM:List Nat:=[1,2,4,8,16,0x80,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 66 66 0x7ffff 13 19 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (122,8) else (119,8)) else (bif bt v 7 then (113,8) else (112,8))) else (bif bt v 6 then (bif bt v 7 then (110,8) else (108,8)) else (bif bt v 7 then (104,8) else (74,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (66,8) else (52,8)) else (bif bt v 7 then (48,8) else (44,8))) else (bif bt v 6 then (bif bt v 7 then (41,8) else (39,8)) else (bif bt v 7 then (37,8) else (36,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (35,8) else (33,8)) else (bif bt v 7 then (29,8) else (28,8))) else (bif bt v 6 then (bif bt v 7 then (24,8) else (4,8)) else (69,7))) else (bif bt v 5 then (bif bt v 6 then (47,7) else (40,7)) else (bif bt v 6 then (38,7) else (31,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (30,7) else (23,7)) else (bif bt v 6 then (20,7) else (19,7))) else (bif bt v 5 then (bif bt v 6 then (18,7) else (14,7)) else (bif bt v 6 then (3,7) else (1,7)))) else (bif bt v 4 then (bif bt v 5 then (25,6) else (22,6)) else (bif bt v 5 then (21,6) else (17,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (10,6) else (2,6)) else (65541,5)) else (bif bt v 4 then (65536,5) else (16,5))) else (bif bt v 3 then (bif bt v 4 then (15,5) else (13,5)) else (bif bt v 4 then (12,5) else (11,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (9,5) else (8,5)) else (bif bt v 4 then (7,5) else (6,5))) else (bif bt v 3 then (bif bt v 4 then (5,5) else (0,5)) else (65544,4))) else (bif bt v 2 then (65542,3) else (65537,3))))
def s15s:=Packed.states g_in5 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_5:=s15s 10 [0xc7acb6c3a3f4235857,0x7e015c8ec4c601ccb9,0x70e01cc48e00c99d58,0x46c03b0a88e196c544,0x23b2e32d9c69]
set_option maxHeartbeats 0 in
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 66 [0]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide+kernel)
def s15_x_5:=toC16 s15_d_5
set_option maxHeartbeats 0 in
theorem s15_n_5:10=s15_d_5.length:=rfl
abbrev s15L6:=LevelN true s15_T 6
theorem s15g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s15_T 5 66 66 10 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s15_PM s15_QM s15_C16 s15_K16 s15_t.perms s15_x_5 Wp hs=true):s15L6 Wp:=levelStep_fast (nl:=10) (nx:=s15_x_5) hs s15_cfg s15_l_5 s15_n_5 rfl h
def s15d6_0:=s15s 40 [0xf596c4c47acb68463f,0x8f5942fac1eb2f9478,0xe84a20be4763b23b1f,0xe3c7e5ce20be20ba4b,0x10a91933d854b10974,0x2a588cba2a23265b15,0xbec523f6271fb128fc,0x91232e9c88fc2a4e44,0x2a58acbe1525d25b0a,0x1862ba13b22ea138fc,0x2d91dc02f9c9c02f0e,0x522771512912f91dc0,0x90064ceec5a3f13180,0x885dc0398a8c680775,0xa8b1797c544a403b8a,0x5e1510bb2d8a8c62f8,0x20f80]
set_option maxHeartbeats 0 in
theorem s15l6_0:s15L6 s15d6_0:=s15g6 (s15h 44 66 [0xfe0e8fde1be3b7c71e,0x7e7a529835de8fe8ed,0x397cf1c67f2764f968,0x7ac33d81174f]) (by decide+kernel)
def s15d6_1:=s15s 30 [0x80571c3805f37b8057,0x1a8fd8cc7ec623f1c3,0x3805528d805e4291fb,0x3f2e780572e9805712,0xf9c985d97d8e47ec6e,0xc2ecb68563f1c342b2,0x5f2e363d2fb1d8fc70,0x68fce34a34bec7e176,0x4bec823f28d4292f9c,0x5d42f1fb218fd0b4e4,0x3238fd9147e85e246]
set_option maxHeartbeats 0 in
theorem s15l6_1:s15L6 s15d6_1:=s15g6 (s15h 36 73 [0x26dc68f1b890c5be09,0xf2427e4d3f5787d7a5,0xee49794894fbc9e3fe,9]) (by decide+kernel)
def s15_d_6:=(s15d6_0 ++ s15d6_1)
theorem s15_l_6:s15L6 s15_d_6:=(LevelN_append s15l6_0 s15l6_1)
def s15_x_6:=toC16 s15_d_6
set_option maxHeartbeats 0 in
theorem s15_n_6:70=s15_d_6.length:=by decide+kernel
abbrev s15L7:=LevelN true s15_T 7
theorem s15g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s15_T 6 66 66 70 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s15_PM s15_QM s15_C16 s15_K16 s15_t.perms s15_x_6 Wp hs=true):s15L7 Wp:=levelStep_fast (nl:=70) (nx:=s15_x_6) hs s15_cfg s15_l_6 s15_n_6 rfl h
def s15d7_0:=s15s 40 [0x1fb248fc7ac7e8623f,0xf131105f0ed105d291,0xc105f28f105f101765,0x964b2f8bd8fc4142fa,0x8fc2a464cbe8423f0a,0xda1525b0a964d2f8c9,0x4be15318be282a4be1,0x15250beb02a4bf602a,0x4317d93c7ec87ac87e,0xae182ecae1a315c3b,0xf0e1805f805225f0c5,0x2a300bf0064cbe1c23,0xae017e032897c5447e,0xbe2a015c3b6017cb,0x8d]
set_option maxHeartbeats 0 in
theorem s15l7_0:s15L7 s15d7_0:=s15g7 (s15h 165 66 [0xf45fb3d64129bd9822,0xcaf0bf79fbd8b72b73,0x73f77665fd8cca8dcd,0x1956323ddbf95a3d87,0x12883d33d4336f67db,0x6172cdb8a3c6b9263d,0x47937d056ea681b837,0x2758b6b493bed79964,0xa4da32af3c94ca936b,0x96542ed8b4b74bc9cc,0x4c97a82be7c8765a6d,0x7637b038ece05ea74c,0xd0e6fa6df6b09b0f43,22]) (by decide+kernel)
def s15d7_1:=s15s 40 [0x4c6015ec402fc68057,0x17c2ee015c2ee017c,0x572900beb2015ca3e,0x9547eca63f3951f948,0xba8663f6571f9078fd,0x3b4bf603b4ba1db18,0xbd8fcdfc7e1da50beb,0x3863f1c38c5f3931f9,0x18be51f18be17718be,0xa1a8fd96c7ecb23f29,0x2ec64cbe5123f2e31f,0x363f0bb4332f9c18fc,0xf4251fb2e8fca347e8,0x85a3]
set_option maxHeartbeats 0 in
theorem s15l7_1:s15L7 s15d7_1:=s15g7 (s15h 175 99 [0xeff806daa57c3bed6b,0x79729d97ab6eca4da1,0xea5f95d78b6753f6c8,0x919ff806faa6bdd561,0xf186926ae81c6edfc9,0x73ac6180e55d2e8afa,0x74a862d187677b68c0,0x3b54075ac61d946c0,0x45215dbb01a6a633b8,0xe99bcb49cd00d55293,0x79a80f152713f4b8f,0xff7fbb9717c06bad34,0x5b87770e03dd56cff7,0x2a6df590943389be4a,0x6ad3b2965b72b2901f,0xd5953fc07dafb33f67,0x22887e0405407fa80f,0x2010357752b86177ed,0x82ab292dd3f4d2c7,0x2a33329afa020ea921]) (by decide+kernel)
def s15d7_2:=s15s 6 [0x1f9748fc48c7a2463f,0xb9c7e38a3f65f]
set_option maxHeartbeats 0 in
theorem s15l7_2:s15L7 s15d7_2:=s15g7 (s15h 30 132 [0x83ec2073138be687b8,0xa3146c393928ba07d3,0x271d1a4b8f219c1c6]) (by decide+kernel)
def s15_d_7:=(s15d7_0 ++ (s15d7_1 ++ s15d7_2))
theorem s15_l_7:s15L7 s15_d_7:=(LevelN_append s15l7_0 (LevelN_append s15l7_1 s15l7_2))
def s15_x_7:=toC16 s15_d_7
set_option maxHeartbeats 0 in
theorem s15_n_7:86=s15_d_7.length:=by decide+kernel
def s15_d_8:=s15s 14 [0xf007e187e1523f103f,0xc61f8a1f8768fc4cc7,0x3c7e1763f1311fd81f,0xa0fd60fca]
set_option maxHeartbeats 0 in
theorem s15_l_8:LevelN true s15_T 8 s15_d_8:=levelStep_fast (nl:=86) (nx:=s15_x_7) (s15h 249 66 [0x274bd894c5a01747b1,0x7d8f311687a23de12,0x5c7a6280947dd14791,0x649405acb8d13940dd,0x2228c8b5e4684661e9,0x597142fdd104488628,0xa6e0524762c20f7bd4,0xaa0f74451094c4eebd,0xba17a17544c5018958,0xb34ed6cc3039a24edd,0xa6041f51868b2f0c44,0x42abfe3a2094d46107,0xca088b8e408d5bdb20,0xc1d0d50a4256ea0315,0xe82308ae157ae4589c,0x78903a4f6dd7029d5b,0xd7750444a7e041b947,0x63f1a7535fdc7f40b8,0xdc1b30097451f72d0a,0x1347315021b990a022,0x5270dc4b]) s15_cfg s15_l_7 s15_n_7 rfl (by decide+kernel)
def s15_x_8:=toC16 s15_d_8
set_option maxHeartbeats 0 in
theorem s15_n_8:14=s15_d_8.length:=rfl
def s15_d_9:=s15s 1 [31]
set_option maxHeartbeats 0 in
theorem s15_l_9:LevelN true s15_T 9 s15_d_9:=levelStep_fast (nl:=14) (nx:=s15_x_8) (s15h 13 66 [0x8888a0823d88]) s15_cfg s15_l_8 s15_n_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)

def s16_T:Nat:=0xeefaeefaeefaeefa
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
def s16_Z:List SliceD:=[]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=fun _ h=>by cases h
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide+kernel)
def s16_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s16_QM:List Nat:=[1,4,0x100,0x1000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (_:Nat):Nat×Nat:=(65536,65536)
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 0 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0xeee2eee2eee2eee2
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s17_B s3_B s3_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s17_QM:List Nat:=[1,4,8,16,0x100,0x1000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (_:Nat):Nat×Nat:=(65536,65536)
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0xeae8ea48eae8ea48
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s18_B s9_B s9_L (by decide+kernel)
theorem s18_s_1:SliceProp true s18_R s18_T (0xcc000000cc,3,[0,2],false):=mkSlice (w:=2) s18_B s0_B s0_L (by decide+kernel)
theorem s18_s_2:SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,4,[3,4,1,2],false):=mkSlice (w:=1) s18_B s16_B s16_L (by decide+kernel)
theorem s18_s_3:SliceProp true s18_R s18_T (0xf000f000f000f0,3,[4,1,0],false):=mkSlice (w:=4) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_4:SliceProp true s18_R s18_T (0xaa00aa00aa00aa,3,[4,1,2],false):=mkSlice (w:=1) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_5:SliceProp true s18_R s18_T (0xcc00cc00cc00cc,4,[4,0,2],false):=mkSlice (w:=2) s18_B s11_B s11_L (by decide+kernel)
theorem s18_s_6:SliceProp true s18_R s18_T (0xcccc0000cccc,4,[3,0,2],false):=mkSlice (w:=2) s18_B s11_B s11_L (by decide+kernel)
theorem s18_s_7:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false):=mkSlice (w:=4) s18_B s17_B s17_L (by decide+kernel)
theorem s18_s_8:SliceProp true s18_R s18_T (0xff000000ff,4,[1,0,2],false):=mkSlice (w:=0) s18_B s8_B s8_L (by decide+kernel)
theorem s18_s_9:SliceProp true s18_R s18_T (0xffff0000ffff,6,[3,1,0,2],false):=mkSlice (w:=0) s18_B s13_B s13_L (by decide+kernel)
theorem s18_s_10:SliceProp true s18_R s18_T (0xf0f00000f0f0,3,[3,1,0],false):=mkSlice (w:=4) s18_B s3_B s3_L (by decide+kernel)
theorem s18_s_11:SliceProp true s18_R s18_T (0xff00ff00ff00ff,6,[4,1,0,2],false):=mkSlice (w:=0) s18_B s12_B s12_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xff000000ff0000,4,[0,1,2],false),(0xcc000000cc,3,[0,2],false),(0xaaaaaaaaaaaaaaaa,4,[3,4,1,2],false),(0xf000f000f000f0,3,[4,1,0],false),(0xaa00aa00aa00aa,3,[4,1,2],false),(0xcc00cc00cc00cc,4,[4,0,2],false),(0xcccc0000cccc,4,[3,0,2],false),(0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false),(0xff000000ff,4,[1,0,2],false),(0xffff0000ffff,6,[3,1,0,2],false),(0xf0f00000f0f0,3,[3,1,0],false),(0xff00ff00ff00ff,6,[4,1,0,2],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s18_s_0
 · exact s18_s_1
 · exact s18_s_2
 · exact s18_s_3
 · exact s18_s_4
 · exact s18_s_5
 · exact s18_s_6
 · exact s18_s_7
 · exact s18_s_8
 · exact s18_s_9
 · exact s18_s_10
 · exact s18_s_11
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(9,[(3,0,2)]),(9,[(0,2,3)]),(11,[]),(11,[(0,2,3)]),(11,[(0,2,3),(3,4,1)]),(9,[(0,2,3),(3,4,1)]),(9,[(3,2,3)]),(9,[(3,2,3),(1,4,0)])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[3,6,9,11,13,14,15,19,21,22,23,25,27,29,30,31],[0,1,2,4,5,7,8,10,12,16,17,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[8,64,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s18_QM:List Nat:=[1,2,4,16,32,0x80,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 19 19 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (37,6) else (36,6)) else (bif bt v 5 then (34,6) else (30,6))) else (bif bt v 4 then (bif bt v 5 then (28,6) else (27,6)) else (bif bt v 5 then (23,6) else (21,6)))) else (bif bt v 3 then (bif bt v 4 then (38,5) else (22,5)) else (bif bt v 4 then (19,5) else (16,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (15,5) else (14,5)) else (bif bt v 4 then (10,5) else (4,5))) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (65544,2)))
def s18s:=Packed.states g_in5 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 5 [0xd9845ec9238e2f649,0x2432ef1c7219768769,0x5da32]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 19 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
def s18_x_3:=toC16 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3:5=s18_d_3.length:=rfl
def s18_d_4:=s18s 29 [0x5454c6148e3d630a4b,0x97269459cb934bbd51,0x4e3c5ecaa71e3717b3,0xb268bdc02ab318bd93,0x2a4962f630a4d17b0f,0x7185238e389092c71c,0xe71287247665805543,0xf00ac38f008eccf008,0x11e033591d9a46e41,0x7191258e387692d0ee,0x938bb44e5da38e471c,0xde1f64766d1790787d,5]
set_option maxHeartbeats 0 in
theorem s18_l_4:LevelN true s18_T 4 s18_d_4:=levelStep_fast (nl:=5) (nx:=s18_x_3) (s18h 9 19 [0x2e71d13983]) s18_cfg s18_l_3 s18_n_3 rfl (by decide+kernel)
def s18_x_4:=toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4:29=s18_d_4.length:=rfl
abbrev s18L5:=LevelN true s18_T 5
theorem s18g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s18_T 4 19 19 29 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s18_PM s18_QM s18_C16 s18_K16 s18_t.perms s18_x_4 Wp hs=true):s18L5 Wp:=levelStep_fast (nl:=29) (nx:=s18_x_4) hs s18_cfg s18_l_4 s18_n_4 rfl h
def s18d5_0:=s18s 40 [0x9e22015c7ac7e8623f,0x6149e1da20ba203ec,0xa1912e8a98dd9bc7e2,0x5d28b0a92eaa18527a,0x78bd8f45ec7e1522f6,0xf64f0a980570a93972,0x8c896c3b42a4b61521,0x7a2aa3f0a918527854,0x805737d1f8418dc554,0xb4484b62421f64f121,0x630a4f4371bb388fc3,0xaf0064caf00a44ae71,0x3ec8f010e48f00e24,0x48e32300ae1db00af0,0x7687d93c71c5f0061]
set_option maxHeartbeats 0 in
theorem s18l5_0:s18L5 s18d5_0:=s18g5 (s18h 51 19 [0x5d40d7475574a8735d,0x5b90eaee7af3ad5503,0xfce3d052f28d41aa5,0x23c]) (by decide+kernel)
def s18d5_1:=s18s 6 [0xc293c83c7e3221f64f,0xec5e5de376731f8768,16]
set_option maxHeartbeats 0 in
theorem s18l5_1:s18L5 s18d5_1:=s18g5 (s18h 12 46 [0x1f5436c7df4b7e932]) (by decide+kernel)
def s18_d_5:=(s18d5_0 ++ s18d5_1)
theorem s18_l_5:s18L5 s18_d_5:=(LevelN_append s18l5_0 s18l5_1)
def s18_x_5:=toC16 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5:46=s18_d_5.length:=by decide+kernel
def s18_d_6:=s18s 11 [0xe007e1523f543f103f,0xfb17c01b9c58fc4847,0xc28bc6447e1da3f0]
set_option maxHeartbeats 0 in
theorem s18_l_6:LevelN true s18_T 6 s18_d_6:=levelStep_fast (nl:=46) (nx:=s18_x_5) (s18h 68 19 [0x69a27ca128a1684c00,0x3c579456a2a9414d00,0x58ad04ebc74a085141,0xeba0b36fcfcea626dc,0x7a3103bdd4149a37]) s18_cfg s18_l_5 s18_n_5 rfl (by decide+kernel)
def s18_x_6:=toC16 s18_d_6
set_option maxHeartbeats 0 in
theorem s18_n_6:11=s18_d_6.length:=rfl
def s18_d_7:=s18s 1 [31]
set_option maxHeartbeats 0 in
theorem s18_l_7:LevelN true s18_T 7 s18_d_7:=levelStep_fast (nl:=11) (nx:=s18_x_6) (s18h 8 19 [0x815780]) s18_cfg s18_l_6 s18_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T:Nat:=0xeaeee800eaeee8
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false):=mkSlice (w:=0) s19_B s10_B s10_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[3,5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,1,2,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000]
def s19_QM:List Nat:=[1,2,4,16,0x100,0x1000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 1 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (_:Nat):Nat×Nat:=(65536,65536)
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_7:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 1 [0]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T:Nat:=0xefefe320efefe32
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s20_B s6_B s6_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x5555555555555555,7,[1,2,3,4],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,4,5,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27],[0,2,3,6,7,8,16,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,16,32,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def s20_QM:List Nat:=[1,4,8,64,0x80,0x100,0x10000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (_:Nat):Nat×Nat:=(65536,65536)
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_7:=s20s 1 [31]
set_option maxHeartbeats 0 in
theorem s20_l_7:LevelN true s20_T 7 s20_d_7:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 1 [0]) s20_cfg (LevelN_nil true s20_T 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T:Nat:=0xff3fef20ff3fef2
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s21_B s4_B s4_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x5555555555555555,7,[1,2,3,4],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,4,5,6,7,9,10,11,12,13,14,15,16,17,20,21,22,23,24,25,26,27],[0,2,3,8,18,19,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def s21_QM:List Nat:=[1,4,8,0x100,0x40000,0x80000,0x10000000,0x20000000,0x40000000,0x80000000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 0x3ff 22 10 0x400 (ofL [0x4010040100401,0x4010040100401,0x4010040100401,0x40100401]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (_:Nat):Nat×Nat:=(65536,65536)
def s21s:=Packed.states g_in5 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_7:=s21s 1 [31]
set_option maxHeartbeats 0 in
theorem s21_l_7:LevelN true s21_T 7 s21_d_7:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 1 [0]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T:Nat:=0xeaeeea00eaeeea
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
def s22_Z:List SliceD:=[]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=fun _ h=>by cases h
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,2,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000]
def s22_QM:List Nat:=[1,4,16,0x100,0x1000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 0 0 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (_:Nat):Nat×Nat:=(65536,65536)
def s22s:=Packed.states g_in5 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [31]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 0 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T:Nat:=0x28a828a828a828a8
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s23_B s8_B s8_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,32,0x80,0x800,0x2000]
def s23_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (_:Nat):Nat×Nat:=(65536,65536)
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T:Nat:=0xaa80aa80aa80aa8
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s24_B s8_B s8_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[8,32,0x80,0x200,0x800]
def s24_QM:List Nat:=[1,2,4,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (_:Nat):Nat×Nat:=(65536,65536)
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T:Nat:=0xee00ee00ee00ee0
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s25_B s8_B s8_L (by decide+kernel)
def s25_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[32,64,0x80,0x200,0x400,0x800]
def s25_QM:List Nat:=[1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (_:Nat):Nat×Nat:=(65536,65536)
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T:Nat:=0xffe0ffe0ffe0ffe
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s26_B s1_B s1_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def s26_QM:List Nat:=[1,0x1000,0x2000,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (_:Nat):Nat×Nat:=(65536,65536)
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_4:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T:Nat:=0x3efe3efe3efe3efe
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s27_B s1_B s1_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s27_QM:List Nat:=[1,0x100,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (_:Nat):Nat×Nat:=(65536,65536)
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_4:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 1 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T:Nat:=0x8a808a808a808a8
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[8,32,0x80,0x800]
def s28_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (_:Nat):Nat×Nat:=(65536,65536)
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 0 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T:Nat:=0xefe0efe0efe0efe
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s29_B s5_B s5_L (by decide+kernel)
def s29_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s29_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (_:Nat):Nat×Nat:=(65536,65536)
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 1 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T:Nat:=0xaafcaafcaafcaafc
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s30_B s3_B s3_L (by decide+kernel)
def s30_Z:List SliceD:=[(0x3333333333333333,3,[0,2,3],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s30_QM:List Nat:=[1,2,0x100,0x400,0x1000,0x4000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (_:Nat):Nat×Nat:=(65536,65536)
def s30s:=Packed.states g_in4 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_3:=s30s 1 [15]
set_option maxHeartbeats 0 in
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T:Nat:=0x2eee2eee2eee2eee
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s31_B s5_B s5_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s31_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (_:Nat):Nat×Nat:=(65536,65536)
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_3:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_3:LevelN true s31_T 3 s31_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 1 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T:Nat:=0x9898989898989898
def s32_R:List Nat:=[0,1,2]
def s32_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s32_B s0_B s0_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[8,16,0x80]
def s32_QM:List Nat:=[1,2,4,32,64]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 31 3 5 32 0x421 0x7fff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (_:Nat):Nat×Nat:=(65536,65536)
def s32s:=Packed.states g_in3 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_3:=s32s 1 [7]
set_option maxHeartbeats 0 in
theorem s32_l_3:LevelN true s32_T 3 s32_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 1 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def stop_T:Nat:=0x77cc76fe72fa0000
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,16,17),(1,25,27),(2,16,20),(3,19,27),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xa0a0000000000000,3,[1,3],false):=mkSlice (w:=53) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x1100110011001100,4,[2,4,5],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xf0000000000,3,[0,1],false):=mkSlice (w:=40) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x1111111111111111,6,[3,2,4,5],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x20002000200020,3,[4,5],false):=mkSlice (w:=5) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xff0000000000,4,[2,0,1],false):=mkSlice (w:=40) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xf0f0000000000000,4,[1,3,0],false):=mkSlice (w:=52) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0x22002200220022,3,[4,5],false):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0x55005500550055,6,[1,2,5,4],false):=mkSlice (w:=0) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x11001100110011,4,[2,4,5],false):=mkSlice (w:=0) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x1111111100000000,3,[3,2,4],false):=mkSlice (w:=32) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0x1111000011110000,3,[3,2,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xff000000ff00,5,[5,2,0,1],false):=mkSlice (w:=8) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xffff00000000,5,[2,0,1,3],false):=mkSlice (w:=32) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xcccc0000,3,[2,0,3],false):=mkSlice (w:=18) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xff000000,3,[2,0,1],false):=mkSlice (w:=24) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,7,[4,5,1,3],false):=mkSlice (w:=5) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0x33003300330033,5,[0,2,4,5],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xf000f000f000f00,7,[5,4,0,1],false):=mkSlice (w:=8) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0x202020202020202,4,[3,4,5],false):=mkSlice (w:=1) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x3000300030003,4,[0,4,5],false):=mkSlice (w:=0) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xf0000000f00,4,[5,0,1],false):=mkSlice (w:=8) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xf0f00000f0f0000,7,[5,0,1,3],false):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0x300030003000300,4,[0,4,5],false):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xcccccccc,4,[4,2,0,3],false):=mkSlice (w:=2) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f00000000,4,[0,1,3],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xf0f0f0f00000000,7,[4,1,3,0],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0x55000000550000,3,[1,2,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0x303030303030303,6,[3,0,4,5],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xf000f0000000000,4,[4,0,1],false):=mkSlice (w:=40) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xf000f000f000f,6,[1,0,5,4],false):=mkSlice (w:=0) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xff00ff0000000000,5,[2,4,0,1],false):=mkSlice (w:=40) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0x10001000100010,3,[4,5],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xffffffff00000000,8,[2,4,1,3,0],false):=mkSlice (w:=32) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xffff0000,4,[2,0,1,3],false):=mkSlice (w:=16) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[5,4,2,0,1],false):=mkSlice (w:=8) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[2,5,0,3],false):=mkSlice (w:=18) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[2,5,0,1,3],false):=mkSlice (w:=16) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xf0f00000f0f,5,[5,0,1,3],false):=mkSlice (w:=0) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0x5555555555555555,8,[5,2,4,1,3],false):=mkSlice (w:=0) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0x303030300000000,3,[3,0,4],false):=mkSlice (w:=32) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0x1010101010101010,4,[3,4,5],false):=mkSlice (w:=4) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xcccccccccccccccc,5,[5,4,2,0,3],false):=mkSlice (w:=2) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[5,4,0,3],false):=mkSlice (w:=2) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xc0c00000c0c0000,3,[5,0,3],false):=mkSlice (w:=18) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0xa0a000000000000,3,[1,3],false):=mkSlice (w:=49) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xff00ff00,4,[4,2,0,1],false):=mkSlice (w:=8) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0x303000003030000,3,[3,0,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xff000000ff0000,4,[1,0,2,5],false):=mkSlice (w:=16) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xf0f000000000000,4,[1,3,0],false):=mkSlice (w:=48) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xf0000000f0000,3,[1,0,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,3,4],true):=mkSlice (w:=33) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xf0000000f000000,3,[5,0,1],false):=mkSlice (w:=24) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,10,[5,4,0,1,3],false):=mkSlice (w:=0) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xa000a000a000a,4,[1,4,5],false):=mkSlice (w:=1) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xff000000ff000000,4,[2,5,0,1],false):=mkSlice (w:=24) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,7,[4,5,1,3],false):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0x50005000500050,4,[1,4,5],false):=mkSlice (w:=4) stop_B s11_B s11_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xa0a0000000000000,3,[1,3],false),(0x1100110011001100,4,[2,4,5],false),(0xf0000000000,3,[0,1],false),(0x1111111111111111,6,[3,2,4,5],false),(0x20002000200020,3,[4,5],false),(0xff0000000000,4,[2,0,1],false),(0xf0f0000000000000,4,[1,3,0],false),(0x22002200220022,3,[4,5],false),(0x55005500550055,6,[1,2,5,4],false),(0x11001100110011,4,[2,4,5],false),(0x1111111100000000,3,[3,2,4],false),(0x1111000011110000,3,[3,2,5],false),(0xff000000ff00,5,[5,2,0,1],false),(0xffff00000000,5,[2,0,1,3],false),(0xcccc0000,3,[2,0,3],false),(0xff000000,3,[2,0,1],false),(0xa0a0a0a0a0a0a0a0,7,[4,5,1,3],false),(0x33003300330033,5,[0,2,4,5],false),(0xf000f000f000f00,7,[5,4,0,1],false),(0x202020202020202,4,[3,4,5],false),(0x3000300030003,4,[0,4,5],false),(0xf0000000f00,4,[5,0,1],false),(0xf0f00000f0f0000,7,[5,0,1,3],false),(0x300030003000300,4,[0,4,5],false),(0xcccccccc,4,[4,2,0,3],false),(0xf0f00000000,4,[0,1,3],false),(0xf0f0f0f00000000,7,[4,1,3,0],false),(0x55000000550000,3,[1,2,5],false),(0x303030303030303,6,[3,0,4,5],false),(0xf000f0000000000,4,[4,0,1],false),(0xf000f000f000f,6,[1,0,5,4],false),(0xff00ff0000000000,5,[2,4,0,1],false),(0x10001000100010,3,[4,5],false),(0xffffffff00000000,8,[2,4,1,3,0],false),(0xffff0000,4,[2,0,1,3],false),(0xff00ff00ff00ff00,8,[5,4,2,0,1],false),(0xcccc0000cccc0000,4,[2,5,0,3],false),(0xffff0000ffff0000,8,[2,5,0,1,3],false),(0xf0f00000f0f,5,[5,0,1,3],false),(0x5555555555555555,8,[5,2,4,1,3],false),(0x303030300000000,3,[3,0,4],false),(0x1010101010101010,4,[3,4,5],false),(0xcccccccccccccccc,5,[5,4,2,0,3],false),(0xc0c0c0c0c0c0c0c,4,[5,4,0,3],false),(0xc0c00000c0c0000,3,[5,0,3],false),(0xa0a000000000000,3,[1,3],false),(0xff00ff00,4,[4,2,0,1],false),(0x303000003030000,3,[3,0,5],false),(0xff000000ff0000,4,[1,0,2,5],false),(0xf0f000000000000,4,[1,3,0],false),(0xf0000000f0000,3,[1,0,5],false),(0xa0a0a0a00000000,4,[1,3,4],true),(0xf0000000f000000,3,[5,0,1],false),(0xf0f0f0f0f0f0f0f,10,[5,4,0,1,3],false),(0xa000a000a000a,4,[1,4,5],false),(0xff000000ff000000,4,[2,5,0,1],false),(0xa0a0a0a0a0a0a0a,7,[4,5,1,3],false),(0x50005000500050,4,[1,4,5],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact stop_s_0
 · exact stop_s_1
 · exact stop_s_2
 · exact stop_s_3
 · exact stop_s_4
 · exact stop_s_5
 · exact stop_s_6
 · exact stop_s_7
 · exact stop_s_8
 · exact stop_s_9
 · exact stop_s_10
 · exact stop_s_11
 · exact stop_s_12
 · exact stop_s_13
 · exact stop_s_14
 · exact stop_s_15
 · exact stop_s_16
 · exact stop_s_17
 · exact stop_s_18
 · exact stop_s_19
 · exact stop_s_20
 · exact stop_s_21
 · exact stop_s_22
 · exact stop_s_23
 · exact stop_s_24
 · exact stop_s_25
 · exact stop_s_26
 · exact stop_s_27
 · exact stop_s_28
 · exact stop_s_29
 · exact stop_s_30
 · exact stop_s_31
 · exact stop_s_32
 · exact stop_s_33
 · exact stop_s_34
 · exact stop_s_35
 · exact stop_s_36
 · exact stop_s_37
 · exact stop_s_38
 · exact stop_s_39
 · exact stop_s_40
 · exact stop_s_41
 · exact stop_s_42
 · exact stop_s_43
 · exact stop_s_44
 · exact stop_s_45
 · exact stop_s_46
 · exact stop_s_47
 · exact stop_s_48
 · exact stop_s_49
 · exact stop_s_50
 · exact stop_s_51
 · exact stop_s_52
 · exact stop_s_53
 · exact stop_s_54
 · exact stop_s_55
 · exact stop_s_56
 · exact stop_s_57
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(16,[(2,1,2)]),(25,[]),(3,[(0,2,3)]),(8,[(3,0,2)]),(26,[]),(27,[]),(16,[(2,0,2)]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(18,[(2,0,3)]),(35,[(2,0,4)]),(36,[]),(37,[(2,1,3)]),(38,[]),(8,[(0,2,3)]),(39,[]),(40,[]),(41,[]),(26,[(3,1,3)]),(42,[]),(43,[]),(26,[(2,0,1)]),(16,[(2,0,3)]),(22,[(0,1,2)]),(22,[(0,1,3)]),(26,[(0,2,3)]),(22,[(2,0,2)]),(26,[(3,1,2)]),(16,[(2,1,3)]),(39,[(0,0,2)]),(26,[(0,1,3)]),(44,[]),(39,[(1,0,2)]),(45,[]),(46,[]),(39,[(2,0,2)]),(47,[]),(35,[(1,1,4)]),(48,[]),(39,[(3,0,2)]),(8,[(3,2,3)]),(33,[(0,2,3)]),(33,[(3,2,3)]),(37,[(0,1,3)]),(49,[]),(50,[]),(26,[(0,1,2)]),(37,[(0,3,4)]),(39,[(1,0,2),(2,5,3)]),(18,[(2,0,2)]),(22,[(2,1,2)]),(37,[(2,1,4)]),(18,[(2,2,3)]),(33,[(0,2,4)]),(3,[(0,2,3),(3,4,1)]),(39,[(2,0,3)]),(30,[(0,2,3)]),(37,[(0,1,4)]),(18,[(0,0,2)]),(37,[(3,3,4)]),(37,[(1,3,4)]),(28,[(0,2,3)]),(18,[(1,1,2)]),(22,[(0,2,3)]),(30,[(3,0,2)]),(18,[(1,1,3)]),(22,[(2,0,3)]),(18,[(3,1,2)]),(39,[(3,0,2),(1,5,3)]),(33,[(1,1,2)]),(8,[(3,2,3),(1,4,0)]),(37,[(2,3,4)]),(8,[(0,2,3),(3,4,1)]),(22,[(3,2,3)]),(26,[(0,1,3),(3,4,2)]),(51,[]),(39,[(2,2,4)]),(39,[(2,0,4)]),(39,[(0,0,2),(3,5,1)]),(52,[]),(39,[(2,0,4),(3,5,2)]),(39,[(1,0,2),(0,5,1)]),(37,[(2,2,4)]),(22,[(1,2,3)]),(39,[(2,0,3),(0,5,2)]),(39,[(2,2,4),(3,5,0)]),(53,[(0,0,1),(2,5,3)]),(37,[(0,2,4),(3,5,1)]),(33,[(3,2,4),(3,5,3)]),(22,[(0,0,3)]),(37,[(0,2,3),(3,5,1)]),(39,[(0,0,1)]),(39,[(0,1,2)]),(22,[(0,2,3),(3,4,0)]),(53,[(3,3,0),(0,4,1),(1,5,6)]),(53,[(0,0,3),(3,5,1)]),(53,[(3,3,0),(0,4,1),(2,5,6)]),(53,[(2,0,3),(3,3,4)]),(53,[(2,0,3),(0,5,1)]),(53,[(2,0,3),(3,5,1)]),(39,[(0,0,2),(1,5,1)]),(39,[(2,1,2)]),(39,[(3,0,1)]),(53,[(0,0,1),(1,5,3)]),(53,[(2,0,3),(0,5,4)]),(54,[]),(39,[(2,0,3),(2,5,2)]),(22,[(2,0,2),(3,4,1)]),(55,[]),(53,[(3,3,1),(0,5,0),(3,6,2)]),(53,[(2,0,3),(2,2,3)]),(53,[(2,0,3),(2,1,3)]),(53,[(0,4,0),(3,5,1),(1,6,3)]),(39,[(2,0,3),(2,0,2)]),(53,[(0,0,1),(3,5,2)]),(53,[(0,0,1),(3,3,4)]),(53,[(2,0,3),(3,5,4)]),(39,[(0,0,2),(2,5,4)]),(39,[(2,0,3),(0,0,2)]),(37,[(0,3,4),(1,3,4)]),(53,[(2,0,3),(3,5,2)]),(39,[(3,4,0),(3,5,2),(1,3,6)]),(53,[(0,1,4),(3,5,0)]),(53,[(0,3,4),(0,0,1)]),(53,[(0,0,4),(3,5,1)]),(53,[(0,2,4),(0,0,1)]),(53,[(0,0,1)]),(18,[(2,0,3),(2,2,3)]),(53,[(3,3,1),(3,5,0),(3,3,0)]),(53,[]),(53,[(0,0,1),(2,2,3)]),(53,[(0,2,3),(0,0,1)]),(56,[(2,1,2)]),(53,[(0,0,3),(3,3,4)]),(53,[(0,1,4),(2,0,3)]),(53,[(2,1,3)]),(53,[(0,0,4)]),(53,[(0,1,4)]),(53,[(2,0,3)]),(53,[(0,3,4),(2,0,3)]),(53,[(2,1,3),(2,2,3)]),(26,[(2,0,1),(3,1,3)]),(53,[(0,3,4),(3,5,1)]),(53,[(0,1,3),(3,5,0)]),(53,[(3,3,4)]),(57,[]),(53,[(0,1,4),(1,5,3)]),(53,[(0,0,4),(1,5,3)]),(53,[(2,1,3),(3,5,0)]),(53,[(2,0,3),(0,2,4)]),(53,[(0,3,4),(3,5,0)]),(22,[(2,0,2),(0,2,3)]),(39,[(3,0,2),(2,2,4)]),(53,[(0,2,4)]),(39,[(2,2,4),(2,0,3)]),(53,[(2,1,3),(3,5,2)]),(53,[(3,3,0),(0,5,1),(3,6,2)]),(53,[(2,0,3),(0,2,3)]),(53,[(3,3,4),(3,5,0)]),(53,[(2,0,3),(0,5,2)]),(53,[(0,0,1),(0,5,2)]),(22,[(3,2,3),(3,4,1)]),(53,[(0,2,3)]),(39,[(2,0,2),(2,0,4)]),(53,[(0,3,4)]),(53,[(0,0,3)]),(53,[(0,1,3)]),(39,[(2,1,2),(1,5,3)]),(39,[(3,0,1),(1,5,3)]),(56,[]),(18,[(2,0,3),(1,4,2)]),(53,[(2,1,3),(3,3,4)]),(53,[(2,2,3)]),(39,[(2,2,4),(0,0,2)]),(53,[(0,0,3),(2,1,3)]),(53,[(0,2,4),(3,3,0),(1,6,5)]),(39,[(2,0,3),(2,5,4)]),(39,[(2,0,4),(0,0,2)]),(39,[(3,0,2),(3,5,1)]),(39,[(0,0,1),(0,1,2)]),(39,[(3,4,0),(3,5,2),(3,2,0)]),(53,[(3,3,4),(3,5,1)]),(53,[(0,1,3),(2,0,3)]),(39,[(2,0,2),(3,5,1)]),(39,[(3,3,0),(0,5,2),(3,6,1)]),(39,[(0,1,2),(3,5,0)]),(39,[(3,3,0),(3,4,2),(3,6,5)]),(39,[(2,1,2),(3,0,1)]),(39,[(2,1,2),(3,5,0)]),(53,[(2,1,3),(0,2,4)]),(39,[(0,0,1),(3,5,2)]),(39,[(3,4,0),(3,5,2),(0,2,0)]),(39,[(2,0,4),(2,0,3)]),(39,[(0,0,1),(0,5,2)]),(53,[(0,0,3),(2,2,3)]),(53,[(3,3,0),(3,5,2),(0,5,1)]),(39,[(3,0,1),(3,5,2)]),(39,[(0,2,0),(2,1,5),(1,6,3)]),(39,[(0,1,2),(2,0,2)]),(26,[(3,1,2),(0,2,3)]),(26,[(3,1,2),(3,4,3)]),(39,[(0,2,0),(1,1,5),(3,4,5)]),(39,[(3,4,2),(2,2,0),(1,6,3)]),(39,[(2,0,3),(0,1,2)]),(39,[(2,0,3),(2,1,2)]),(39,[(2,0,3),(0,0,1)]),(39,[(2,1,2),(0,0,2)]),(53,[(0,2,4),(3,3,1),(1,6,5)]),(53,[(3,3,1),(3,3,0),(3,6,2)]),(39,[(2,2,4),(0,0,1)]),(39,[(3,3,0),(2,5,4),(2,5,2)]),(39,[(2,0,3),(0,5,1)]),(53,[(0,2,3),(3,3,0),(0,6,1)]),(39,[(2,0,4),(0,1,2)]),(39,[(3,3,0),(2,5,4),(3,6,2)]),(39,[(2,1,2),(1,5,3),(2,1,0)]),(39,[(2,2,4),(0,1,2)]),(39,[(2,0,4),(0,0,1)]),(39,[(3,3,0),(3,4,2),(3,6,0)]),(39,[(3,3,0),(3,4,0),(3,6,2)]),(39,[(0,1,2),(0,0,2)]),(39,[(3,3,0),(0,2,0),(2,1,6)]),(53,[(3,3,1),(3,5,2),(3,3,0)]),(39,[(0,1,2),(3,4,0),(3,6,2)]),(39,[(2,1,0),(1,5,3),(3,4,2)]),(39,[(2,1,2),(3,4,0),(1,5,6)]),(39,[(3,3,0),(0,1,2),(3,6,0)]),(39,[(3,4,0),(3,5,2),(0,2,0),(2,1,7)]),(39,[(0,2,0),(2,1,5),(1,6,4),(0,7,2)]),(39,[(2,1,2),(2,0,4)]),(18,[(1,1,3),(2,4,2)]),(39,[(2,1,2),(1,5,3),(3,4,0)]),(39,[(3,3,0),(2,1,2),(3,6,5)]),(39,[(3,0,1),(2,2,4)]),(37,[(2,1,4),(3,5,2)]),(53,[(0,1,0),(2,2,5),(1,6,3)]),(39,[(3,4,2),(0,2,0),(2,1,6)]),(39,[(0,2,0),(2,1,5),(1,6,4)]),(39,[(0,1,2),(3,5,0),(3,4,0)]),(39,[(2,1,2),(1,5,3),(3,4,0),(3,7,2)]),(53,[(3,3,1),(3,5,2),(3,6,0)]),(39,[(3,4,0),(0,2,0),(2,1,6)]),(39,[(0,1,0),(3,5,2),(3,4,2)]),(39,[(2,1,2),(3,4,0),(3,6,2),(1,3,7)]),(53,[(3,3,0),(3,5,2),(3,6,1)]),(39,[(2,1,2),(3,4,0),(3,6,2)]),(39,[(0,2,0),(2,1,5),(3,4,5)]),(39,[(0,1,2),(3,4,0),(3,6,2),(1,3,7)]),(53,[(3,3,4),(3,5,2)]),(18,[(1,2,3),(2,2,3)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[17,19,20,21,22,23,25,28,29,30,33,34,35,36,37,38,39,41,42,44,45,46,50,51,54,55,56,57,58,60,61,62],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,24,26,27,31,32,40,43,47,48,49,52,53,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x10000000,0x20000000,0x40000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x1000000,0x4000000,0x8000000,0x80000000,0x100000000,0x10000000000,0x80000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x800000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 280 280 0xffffffff 32 32 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (76,11)) else (65539,10)) else (bif bt v 9 then (116,10) else (114,10))) else (bif bt v 8 then (bif bt v 9 then (108,10) else (104,10)) else (bif bt v 9 then (101,10) else (99,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (90,10) else (89,10)) else (bif bt v 9 then (87,10) else (86,10))) else (bif bt v 8 then (bif bt v 9 then (85,10) else (83,10)) else (bif bt v 9 then (81,10) else (80,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (79,10) else (77,10)) else (bif bt v 9 then (75,10) else (74,10))) else (bif bt v 8 then (bif bt v 9 then (69,10) else (65,10)) else (bif bt v 9 then (63,10) else (62,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (61,10) else (52,10)) else (102,9)) else (bif bt v 8 then (100,9) else (91,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (78,9) else (73,9)) else (bif bt v 8 then (72,9) else (71,9))) else (bif bt v 7 then (bif bt v 8 then (70,9) else (67,9)) else (bif bt v 8 then (60,9) else (59,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (58,9) else (57,9)) else (bif bt v 8 then (56,9) else (55,9))) else (bif bt v 7 then (bif bt v 8 then (54,9) else (53,9)) else (bif bt v 8 then (48,9) else (43,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (39,9) else (38,9)) else (bif bt v 8 then (36,9) else (35,9))) else (bif bt v 7 then (bif bt v 8 then (33,9) else (26,9)) else (bif bt v 8 then (23,9) else (21,9)))) else (bif bt v 6 then (bif bt v 7 then (84,8) else (68,8)) else (bif bt v 7 then (64,8) else (51,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (50,8) else (46,8)) else (bif bt v 7 then (45,8) else (44,8))) else (bif bt v 6 then (bif bt v 7 then (42,8) else (41,8)) else (bif bt v 7 then (40,8) else (34,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (32,8) else (31,8)) else (bif bt v 7 then (29,8) else (20,8))) else (bif bt v 6 then (bif bt v 7 then (13,8) else (2,8)) else (49,7))) else (bif bt v 5 then (bif bt v 6 then (47,7) else (37,7)) else (bif bt v 6 then (30,7) else (28,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (27,7) else (25,7)) else (bif bt v 6 then (24,7) else (22,7))) else (bif bt v 5 then (bif bt v 6 then (15,7) else (14,7)) else (bif bt v 6 then (12,7) else (6,7)))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (5,7) else (0,7)) else (19,6)) else (bif bt v 5 then (18,6) else (17,6))) else (bif bt v 4 then (bif bt v 5 then (16,6) else (9,6)) else (bif bt v 5 then (7,6) else (4,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (3,6) else (1,6)) else (65544,5)) else (bif bt v 4 then (65541,5) else (11,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (10,5) else (8,5)) else (65543,4)) else (bif bt v 3 then (65542,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 18 [0x40010f781e05e2d0b8,0x3c1d324c713a3cc902,0x8f0399645907f87eb2,0x8e26473698f00fd649,0x80479e0c8120293649,0x90023d987821f8e4c7,0xe01be007b4e2a88825,0x23cf0619c202d0e49,0xaa1a40058465410450,0x5cf]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 280 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide+kernel)
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:18=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 280 280 18 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=18) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x6847e5d04080680918,0x3a802e6809187cd0ba,0x9c13044d131f111a04,0xe00179b40498055806,0xa303ded011f0f9a023,0x800d0bd4f800d01065,0x98340498f800d0404f,0x22340833c803424106,0xbdda1f0014340834c,0xf073a98baf4d301f00,0xf01ded131f0003bda1,0x6b11a17d9e45f2d131,0x740072c4024610f781,0x72e80083923e041d31,0x2125d005020e7c4410,0x2011f01def841f0cea,0x4417000f2e1009487c,0x81013e3d048883e0bc,0x246055d708048c0488,0x7c20404f85cf840]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 4 280 [0xc75c229]) (by decide+kernel)
def stopd5_1:=stops 40 [0x21114f80088608f8,0x8e0041f00056432cda,0x99dcf808f007842508,0xf42b27c7a7c20f801e,0x7a109406cfa107c00,0x42cea08f0021b250e8,0x3e00066b3c9f0004d4,0xc000cd1353e0335f08,0x4f81354c5d10888c07,0xf0422019ecf800a04d,0x62e8033e9748920041,0x2cf821300cfe7c0aca,0x4ba742131d411e011,0x814c5d120a62e83fc9,0x89a48f82931098ea6,0x287c20f800a113cf80,0x22c01c124c0b384c79,0x808753e705d1688e0f,0x21e401c120d14c223,0x3e7040f27ce]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 8 280 [0xad16a8fcb2b46a251]) (by decide+kernel)
def stopd5_2:=stops 40 [0x479447010e27ce0b2,0x4107250f950e3e1f38,0x4f8734ba7c2125d445,0x4c00228923e1f0b197,0xa0f324071303cc9014,0xf3240692818799204,0xd00648130c4019204c,0x1cfa03e003210d3e1,0x42cac901f1119203e0,0x3cc92200c832ce22,0x19364880322153c9d,0x742790064216512274,0xc22430032c8890064,0x324496324c7900659,0x263cb1006461121988,0xc34910c00cae244c8a,0xc92278c931e40195,0x898f2740191a48863a,0x498f20ff6415a79323,0x6415a98f21376]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 15 282 [0x5211296508846594a5,0xe25284]) (by decide+kernel)
def stopd5_3:=stops 40 [0x2fd6498f22956498f2,0x6421a7c0c001fac930,0xd3101f002620e89844,0x3101c4c004c4051303,0x3204c1d1e0c812201,0x501f00090d01f011e0,0x12608a61931e40072,0x9000c32ed922001ab3,0x5fa0c980008b0c1968,0x3263c8022a863c8004,0xdc130013076e4c022c,0x2600056c10e4c004c1,0xf6821c983e0c087,0x23930001810e0cb54,0x2601810e4c98000c2,0xc80077861c987a0c3b,0x1de187264c0322ba63,0xe800a39c40051ee1c4,0x970953c8004d9229e4,0xc910009b0953091002,0xc8004ddc388004d9c6,0x88136750009b4593]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 12 287 [0xa63411268cb2945229,0x29bd9]) (by decide+kernel)
def stopd5_4:=stops 40 [0x8008784d9d51026caa,0x8005786488022d863c,0xadb63a800ad8889e4e,0x4215489f0645d3c800,0xf2001873db2440030,0xba0df0130f2003333,0x3c4f201302dcf27d3,0x1953c805a980930013,0x4412e8017fd43c804c,0x988be7900981966d4c,0x4c4613c804cc87900,0xf2c40261e402d4c3c0,0x262e9d009879009970,0x5b0933cbd048863e26,0x6e0913e0c12679001,0xb73c800f6f43c837c0,0x8807e0c19689003010,0xfde8326011e00f064,0x807a0c91004630c790,0x19b2440032329e4e,0x8f]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 15 291 [0x5422532a652a114aa1,0x14a315374890a]) (by decide+kernel)
def stopd5_5:=stops 40 [0xcd0c9800b41842d22,0xe43c825c3263c805a,0x3263c96001c93c8018,0xc9287900b4a0326168,0x3033cbf064c79001,0x64c71047803033c9d,0x990c5907f87e863c9d,0xfd0c98f21d10c98f23,0x418e6d31e487e98ba0,0x8ce1931e45261931c,0xf071823e001218869f,0x2797024084be1d32e9,0x2e8f0619c611e7901d,0x3052172e823c00619e,0x61e8c1cb9008d3b0f2,0x80a7d48f80df002a92,0xe00f0a48400a309049,0xa6c90ba01e8524211,0x8c23c00a30b4c023c0,0x9365262931c6e85263,0x22186]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 25 294 [0x29fa8dc52d04493f37,0x2c5a2929e29188a7e6,0x3516a354112549f089,0x969]) (by decide+kernel)
def stopd5_6:=stops 40 [0x46b247c16002724930,0xf05e238b9f461e5c80,0xcf8008da48f87d4871,0x4a9e4f8254b200a11b,0x25491410454002388,0x421c400254c4422440,0x422451025421c400c4,0x32adf088964011cc25,0x91200baa0208a83e3a,0x15065410458002ea80,0x1332c0541610411500,0x24c066c0543ca2041,0x8f20df0150f201faa,0xaa103c973ea46d3ea8,0x8224faa164faa174f,0xa87900475a879005d5,0x126002d54049823b80,0x2c232a09120047b50,0xd0488539f0f8754ba0,0x708882449f088823cb,0x5f5f15601]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 12 296 [0xab45ff208aa4a855d7,98]) (by decide+kernel)
def stopd5_7:=stops 19 [0x658bea3c9568f240ab,0x1044cc4ccb00d06226,0x23d9e400a649041a61,0x498001390d13c823c0,0x47f247c23e801392,0x48e7900139241a298,0x91e21e61fac8f419d0,0x1ed29c8f6616b983f5,0xad8889e568724b50df,0x890b08ca8208828ab8,0xabae11104]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 6 284 [0x940093009280918112,0]) (by decide+kernel)
def stop_d_5:=(((stopd5_0 ++ stopd5_1) ++ (stopd5_2 ++ stopd5_3)) ++ ((stopd5_4 ++ stopd5_5) ++ (stopd5_6 ++ stopd5_7)))
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append (LevelN_append (LevelN_append stopl5_0 stopl5_1) (LevelN_append stopl5_2 stopl5_3)) (LevelN_append (LevelN_append stopl5_4 stopl5_5) (LevelN_append stopl5_6 stopl5_7)))
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:299=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 280 280 299 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=299) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x4648344f92c14648f9,0x3430952400d012701,0xd081f410201a1f490,0x1a02089c005cd0fa0,0x1a0430953000d02254,0x134349c0c0089a2700,0x109a1f427601a1f401,0x3405b9380090208f80,0xd0126000245a024e00,0x24e00340441380ab00,0xc00680b827011201a0,0xe7411f002134049,0x1e68093800d01041a6,0xa68093800d01364e00,0x469381801a024e004,0x1a64300340834c8034,0x6810661326001a04,0xf8b43e80340833499,0x28f343e80340cb3e80,0xf3434950c0079a255,0x18700d0fa01e9a1f00]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 57 280 [0xcb2713b2c9d0892b1f,0x517bd2c7d7f274822a,0x538cc5594bcb1294a8,0x453e4994a524aff2f9,0x9f6894b5890655fe5b,0]) (by decide+kernel)
def stopd6_1:=stops 40 [0x4300346c95346d80fa,0x400335a1f001a0859f,0x43001ce9f42fe01a1f,0xfa0ff18d0fabc01a1f,0x262e86344c7d006898,0xa00d091f001a123e9a,0x8687d44685d0088d0f,0x43da1f4014343e002,0x2cad0fa01d9a1f40,0xaae6808dd0816808dd,0x6291ed0a37855b4e07,0x207ccfa249245e3438,0x83d5380039620fa00,0x8dc7d0019f107d0010,0x10812a3c201204e0f0,0x80fa3c2101a4a861e,0x21a7d084098fa17f1,0x12409c001a1407d001,0x882101f4004]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 56 298 [0x93fcdc4ea7fd2ba49f,0xe10cc48d6ba5d4f8c4,0x4b78efa96e88cbdf5c,0x3e935cfe25fc95077d,0x7b92a22945e82f18ff,0x7bce844b5fcf7]) (by decide+kernel)
def stopd6_2:=stops 40 [0x281081380020864fa,0x5944203e80083a53e8,0x6001073e80083823e0,0x83983e98001073e8,0xc004185a000839a3e8,0x824e0204b00109c242,0x7d5e2c0042705800d1,0x24e0b001a13e8b084c,0x109c168820fa2c0041,0x3e000849d39f458028,0x4c00084983a8008482,0x8100201230004020b1,0x40120c21e4208fcba0,0xc00103ae7d05798a97,0x2bc4603e8005788049,0x42ae2081f4f84043e8,0x5d007c20fa7c2081f,0x41b25400f0820953e1,0x8089c00485087d0010,0x127001718a9f40140,0x5c2]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 54 306 [0x2e5e7e54a54aa4ecbe,0xc6212885538ebbb9ab,0xeae7cfe57c1f1047d2,0x5f9f5f9dd7b54ed6b9,0x3dce10f9272b5f9f5f]) (by decide+kernel)
def stopd6_3:=stops 40 [0x83173e802e100918,0x804116800797084a8,0x44a80080411b2d000f,0x4a84046d812a947840,0x414d9f40040410b,0x80898fa0019a20227,0xa882021d4022080895,0x487107c0010f10112,0x1634893e91084c7c0,0x12262a5d0031904790,0x12221b1f40040ec9f4,0x80063608fa7c2011f4,0x80081a53e807610093,0x40809f4004020cb46,0x4024c7d00f42012700,0xc6411e00068c1744e0,0x938002010f9a7000,0x1f078402dc9c0019f1,0x40ec824e0244c541,0x11c1380911009b270,0x24e0017988049c0558,0x3360040]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 51 283 [0x7087de7fc139083cfe,0x204e8d70ca41ff83fd,0x10fb5c13b35f5fccd5,0xe09458b575c209d9ae,0x9e009c0ef9d04c404,0x2a4a92a09c0]) (by decide+kernel)
def stopd6_4:=stops 40 [0x31d1009380091608f8,0x4744e037c008049c00,0x9c0011d3827011200,0x87c201104e055c4022,0xb0f84023e003e10093,0xc201105a002e100882,0x8f800201106cb4003,0x9300063608f81ef10,0x80434a9c14e8010,0x417a9f0004020cb46,0x404f800201080a700,0x47c0010087d538002,0x3e0008041e29c0031f,0x59c4024e0009a82,0x159047c620020127,0x4024e0006c88049c,0x80834c7d080498f874,0x4820d38003421067d0,0x1069c44101067d0010,0x83e801e6893e802810,0xf40040659c46802468,0xf0ac9f400f09a9]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 81 312 [0xa565f43a579d517cfe,0xb827e73827c027a147,0x78bc09f009e862b156,0xaf17a734a87c62bc1f,0xae70827e0278071d16,0x9ee7178681400ad33,0x1271a517cfe835ce0a,0x75fa2e295aefaa052a,0xd4e89507d513a0faa9,0xa10bfcab681421c46b,0]) (by decide+kernel)
def stopd6_5:=stops 40 [0xd003c212a0064220fa,0x7a1180fa007bb084a9,0x17b883e123c07a109c,0x2301f003d081014e00,0x82153e807a107138f4,0x44363e800acb63e800,0x9a2cfa74004364a836,0x4620fa941b220fa012,0x6a7d0010216512a006,0x109c00942b27d00942,0xcd105369c248800cd,0xae03e8006688289c00,0x1353e859c4603e8009,0x83e0009a983e8600,0x3a93e80083253e8844,0x20a27020a263e8008,0x59347d0c002b27d005,0x7c109800d9109c001,0x9c001053e7d109801,0xe823c0083e023dd001,0x18e80084a80082a13]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 66 323 [0x34123941948251a952,0x462519551292e91caa,0x5e08cb7744e26d4119,0x719652a65208d0a4ca,0xeca38caa4893a22544,0xfdb9cbf6e7ca57d452,0xbd52bb12751f22]) (by decide+kernel)
def stopd6_6:=stops 40 [0x420e263e9d0010692a,0x81f431f083e800e697,0x2b4fa104131f41fe20,0x41f0003bc41f41fe20,0x31f4202b531f4003bc,0x31f01de2131f01de21,0x9f452a2131f45f221,0xa9f43124c41f430012,0x5381a14952e800d0a4,0x8241a29c00104843,0x2082fb3ea20810d3e8,0xa04270014082194e2,0x922f402810413819d0,0xb910091c5020e5e883,0x822f4455708048cae0,0x23d12cbd5026a5ea21,0x7998904bb0f32412f8,0x89e5ea26922f5a3491,0x421411bad1e48bc50,0x2157023742]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 56 341 [0x775dd1a815835c8826,0x5cab9f5f7527dd0564,0x340ac1ae0ad129ea53,0x9549eb5d456bf2ad78,0xc1056805640570056c,0x15e3c9a824b30415d3,0xd18a314829150415f0,0x5640564055c8fa44a,0x5780574]) (by decide+kernel)
def stopd6_7:=stops 40 [0x423c214b50855050f5,0x6430b007099282a32f,0x4580383099302c01c2,0xe8038207d1600e0d26,0x950070082270017383,0xd007010c254c003808,0xc1e1880383c8042707,0x384c5d3a00e0f200e3,0x17401c123e0038247d,0xece0fa00a1c1f511c,0x9c120d13d4b38247a8,0x80384993c8024bb83c,0xe401c0420990049b2c,0x898005ce0f200e081,0x913000e0224401c02,0x104c8024e96401c043,0x84c590084e0f200e01,0x78007048f20093e593,0x3824]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 66 352 [0x55c52aaaca972a4ed3,0x2c32ce2e0a7d23aee2,0x148b831ff0c659c425,0xb3e0aa1707c9707c41,0x1727ea3afe77824120,0x1621972e62]) (by decide+kernel)
def stopd6_8:=stops 40 [0x70790050e0f288e0b2,0x10d9f4595263e8076,0x44547d1600a8927058,0xe54393800a880e4e0b,0x30b43000a820e5a002,0x16304393800a820e,0xa543931f40212a1c9c,0x802a2439380043638f,0xc0050a872711150e3e,0x42481f403b2a1c9,0x908612a0021208227,0x2a087d001cd087d001,0xf95103e800e6903e9f,0xa002c6082270f95174,0x7d00163207d445410e,0x73c9f2a047d001cd04,0x74e1e003293c960032,0xa89068a700151211,0x3e1144917a01284b2,0x6480a2607992]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 71 354 [0xd74f945d1f05a49641,0x5ac0cb08cb18b82e,0xaea96be9c9f615e05b,0xf0f816d23eb6816c25,0xb80f816e0166016d1f,0x105ac05a02d7059c05,0xf0416f016c0169091e,0x72c170016a08e605bc,0x602e402e24a0b80419,0x2e24a0ba8a82e802e]) (by decide+kernel)
def stopd6_9:=stops 40 [0x8019204e0032407130,0xc90184e18006481381,0xf8b23e803240693800,0x8f323e80320cb3e800,0xf323899003cc8a2652,0x3234950c0079925400,0xdb01f430e0191f400f,0x19364a803238d93264,0x64513200c842cfa180,0xc8fa012991c4c804a,0x643c803229813217f0,0x230990c58019264019,0x645132c40191e4b003,0x570f200c8a184c8600,0xc8d26431e006499006,0x191c4c9d0064793c00,0x6323e8032386932180,0x8c931f4019263e83fc,0xc13700c9326498ba1,0x39f2e86006415a99]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 106 374 [0x93aaca9749538a4652,0x7d512a8cb284b5da2a,0x32ebbb5e232cbe988c,0x9532aa4cbb5c221295,0x8a518b92ee88c5c512,0x4e862e2894a995518b,0x28c5c528c5c975c762,0x1e8a7f5d29775ddae5,0x8b8885544e32ac6237,0x7a59aa09c563d18]) (by decide+kernel)
def stopd6_10:=stops 40 [0x2e8044647d006448f8,0x2b23e80087b23ea232,0x36e3e80251ee3e800b,0x6e3899000db8a26478,0xc407c0098090270003,0x409c000c090745c004,0xc00060480a2e078302,0x83202899000c0901c5,0xf0640951e0c80e2647,0x86407d1e0c80d25430,0x19026419014c0990bf,0x131f4e800640996200,0x4e80fa0018434fa0c8,0x3203e8006248138003,0x19027000310c9f510,0xc990b286407d005,0x790c2c0033658861cb,0x99000c43a79000c54a,0xcf22c1931e4580064c,0x4c8b000c49302c0069,0x2c02206]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 67 375 [0x26041790211f6ddc41,0x5097dae5f02f47a583,0x658065406509486606,0x12f8195019425065c0,0xcb1066068ca0cb80cb,0x3320c4a271965f247,0xe40833405d08eb8330,0xb2ab2aa0bd00cd9e05,0x10eb83382b2a]) (by decide+kernel)
def stopd6_11:=stops 40 [0xb0010f0c99168818f2,0x31259e4003543024c0,0x65cf20128354326400,0xc99003c11619320018,0x25045864c80045866,0xb0c6932180022c3264,0xb72e0026021c980008,0xc0880e5c0006043,0x6043970001810ee0b8,0x5c00060439b2e000f0,0x3021cb800941810e,0x87264003021c697018,0x9000c3832d32003e21,0x3c1872c528f061c9,0x61c98003c1871a5886,0x1321870018726403d0,0xc001873658830e6d8,0x3430e4c00061c21699,0x393217f00187264003,0x640030e4c9907f8c0c,0x3c830e4c790c0c3932,0x32001890e4c000d38e,0x11030e3c80440c39]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 73 413 [0xc2fc52ca7124f88241,0x90c75fdfee5e2589a8,0xd7297952f1c79904b5,0xc435197d284a371d72,0xebfa59423afae51710,0x23911beb927c9d276b,0x7a5fa5f9]) (by decide+kernel)
def stopd6_12:=stops 40 [0x43c30e4c80280c3930,0xeacfa002ca18726400,0x39e400f0a39d40051c,0xc1d40051ce1e4f000a,0xe7924001ae2440051c,0x1e491d000c91000c54,0x3d3c8311f97449a003,0xfa0013627e790009b1,0x4d84a9e40026da44,0x3c136750009b2973e8,0x941367d0009b6c7500,0x9b28792c001367900,0x9b38793c001367900,0x9b307530001367500,0x786049c000c3ae7d00,0x2260002bc31c4c8005,0xe805a0c11300970018,0x62e803e0c7d0015b2,0xc04113800188364a9f,0x96800181040935c004,0x60871b2c40030208d,0]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 65 431 [0x97c9975843e2a9bd1f,0x5432855955d708aa31,0x8425286518aa4f4a52,0x2abbcd12484a29942a,0xcde94625aee2e64195,0x64532f85a6]) (by decide+kernel)
def stopd6_13:=stops 40 [0x60971220018aa4f2,0x4003044880061cf3c8,0x440c112a0034e10ea7,0x21e182255103043a80,0x49e50f2580093cf200,0x30018f20018944f200,0x98126790099b8fa25,0xf4026103e804ce8790,0x4c9600980932013381,0xf2013128cfa0130114,0xa7d00985fe7d009950,0x363e801e987d009894,0xc0130f2012a61f4026,0xe4f004c3c804c28792,0x347d0c0130fa0130e1,0xcd8fa001b7744c804c,0x498000910c51320910,0x6643024c839c0060,0xe0c093000188049a64,0x1be003024c807]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 98 437 [0x20db9e06ec07002555,0x8a92a955941b901b80,0x14356f81c21597c0e0,0xa91a579bd655070cd6,0x8c4607180714160e20,0x6b072097c0e38adb2f,0x28f20a541c802a8392,0x39833283960b96507,0x69fac0e78a839c039a,0xb7c0e88a83a04be3f5,0x5074c955541d2359ea,0x4a0ea02e5b81c13d2e,0x30581d6150708f03aa]) (by decide+kernel)
def stopd6_14:=stops 40 [0xad823e8006e9c132,0x4007b411f4f83023e8,0x181065a340030d29f,0x7a0c09380018404fa0,0x5b9e4003020b74c80,0x1e299000c0b2264003,0x24c00060f13c800604,0x4cb1000c0932016830,0xe9d000c0932001815c,0x2001832ce224181263,0x7836448964a3c192,0x7bf064c801eb41932,0xe83603e9d003c19220,0x336c09100f418e265,0x3800c79000d91b244b,0xf066c99000c42a7925,0x230c7d3a0019b24403,0x64c800610b2891003,0x44c804afc1932012ad,0xe49520031e40033431,0xb41b02640031d09]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 103 471 [0xe5299578e273b0c495,0xb0af0465b1a4058a3a,0xa8d16721ecbe8d76d8,0x945aa42c9d2b2a442b,0xa24aa5a00c4e85e455,0xbecabc45ba227034c6,0xea33589751bac9f689,0x506aed1b8c11f3ff2d,0xff966e6c31257d1cac,0x451389fac346fb10c5,0xe8b05196cc130c6d3d,0x8221c3468311b6cb67,0x9611c352e59b9c6d2c]) (by decide+kernel)
def stopd6_15:=stops 40 [0x630990c097001932,0xb74c8012a863c825c,0x12001b21d6a6400364,0x2001b2184486000d91,0x64b00280c992c0c98f,0x402d0630990c016832,0xcc40032244ae0031e,0x20c5131e5880063089,0x800b4863c80280c513,0x6b86922180035c48,0xc01f83264f03263c8,0xf7400326403f063499,0x18a853208f0018f208,0x8d24431d000c913a00,0x4ab2e831c4c793a001,0xde18fa0ff0c15a7900,0x5a98f21370c98f2001,0xc98f20ef0c98fa0c1,0x19322fd0c98f2295,0x2e86000fd0c990c1d1,0x243247c00243]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 109 482 [0x8b54a5546faf54a527,0x70527f0d6be5c544f2,0x86a5e2a96aa6528f8c,0x523f99508e0a371863,0x9fbf52e5c144eccb2d,0x5468952625458a5bd4,0x291962c1486b2b7121,0x664f3bf46e3044e38,0xc22e1bc1a9ba14d829,0x1b051b6c91294afd27,0x27d3828e564fc2a243,0x522f1c34b1949cb0d,0xf6de5907d2ecd]) (by decide+kernel)
def stopd6_16:=stops 40 [0x2422e98000c4843538,0x69f4003120d14c0006,0x4ad2e800e497510308,0x1a62e8007182209c00,0x1c648f80095e5d07,0xf00140719f11038cba,0x81234fab1740096411,0x3a800e982089c005d5,0x11f40074c81f512b04,0x6f87b0096248f87d58,0xb64dbe25b2ee215595,0x480f97c2aa08f9884,0x397b8db7c80bb0af,0x4062e5d801cb048119,0x39608db1cb4180db,0x1d9405d80d0083d538,0x1a07ccfa3c33e80eb,0xd9ed1b8fa0033fa0fa,0x967b8f91d9dc5]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 38 500 [0x3f66bd8682197e9641,0xbff2dc9f09076242a,0xb5b4b1884499c3af1f,0xc62b18adae9037b5fc,0x2da]) (by decide+kernel)
def stopd6_17:=stops 40 [0xf71d6fb717663bb8bb,0xb3b8bb3c1371d67867,0x2e0481193c4101d61,0x9e04110252797203ac,0x93da01204e22044075,0x90008cacf91d90480f,0x94be0480f931d0480f,0xf20011d79f27811040,0x76792d501f21b20901,0x901d6e8f203acc8501,0xc034997675f80bb3dd,0x9213006567ca03a92e,0xed014f9764261b280f,0xa7d04780407c806952,0x1412481380028221,0x3ee8138003ee4327d,0x55a50f33c55a5d805,0x41867c8004187d1310,0x9c4c40020c328989e0,0x1061]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 25 503 [0xf91fe08ba1120f96d6,0x8fddcafd3be08a42d2,0x4be96508dfa]) (by decide+kernel)
def stopd6_18:=stops 40 [0x3c18670f33c18650f3,0x3c18668eb187830ceb,0xc30ca603cc5fc30cbb,0xdd000c33cf1000c33c,0xcf90096e5d861a62e,0x34b9771030cbb00483,0x650c32ec0280c33e40,0x600ec411f201a64bb1,0x1ec018297600ec4e1e,0x32093800352d8eb305,0x48c004c826c9480a41,0x602204c9d600264e36,0xd0010f0993ae204c95,0x217d851320042e3527,0x60e50f33076c5d80,0xb36c034d97660bb0bb,0xad87c8069d2ec06c0c,0x2a9744c36262ec07,0x5481145c000aa44138,1]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 30 505 [0x7f043ae312965f78a5,0xb9465493907c2d726d,0x4ca4aeb8475e]) (by decide+kernel)
def stopd6_19:=stops 40 [0x6a10008f900d3e08f9,0xf80140931004ba08f1,0x20011f200574e09886,0x40832d1914f811f23f,0x2d047c80142027c801,0x24c400a041e298803,0x63e5d00140931c4005,0x923002832ce2262812,0x3879996e02edd003c2,0x51c4c7d0ac07c8032d,0x4d9230028854f301e8,0xb2891806a32edd001,0x144c4025c943cc00a1,0x50f3145131e6003345,0xa4c40281451310043e,0x4611e0051e211ee800,0x6e800a34918c740052,0x61fe282b4f3147131e,0x3cc00778a3e4025d97,0x4c7ca5da62ec5056a6,0x778a]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 49 510 [0xb252c48734a8532a5e,0x20ccaa0ec93b1f2c7f,0x982011a28131e6c823,0x608084018fa6080842,0x63d590163bd82030ec,0x22c420416865a1917,0x96b040a244ca840604,0x547191864f9e0c1028,0x11c63ad82052]) (by decide+kernel)
def stopd6_20:=stops 40 [0x77112dcbb2951498f3,0x24c4b043a63ccb11f9,0xe658025e9e65800439,0xb6c001869b65a20439,0x23e47ed317600c34d1,0x3f65d806a52ec00fd9,0xe114d317601a9cbb88,0x5049270580092924,0x11aa4bb2d10eccf32c,0xec00d5923e46ad3177,0xaacbb883565d804bf2,0xed40363adab4017601,0x221d69823d804c12ec,0x10f3ac49e215624e0,0x1ac4bb6af005d8938,0xc79a61a62ec0261976,0xa98bb8897e5d97ec64,0x20d6976006b491f235,2]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 19 518 [0x9652eba0896b848fa6,0x53294c9f4f875ca241,10]) (by decide+kernel)
def stopd6_21:=stops 40 [0xd5a4093800a06b4f9,0xd665d800498a7c80,0x52ee518797661ed8bb,0x1966d801976c75806b,0x54bb00117e8f900116,0x10e46422d3176011,0x65f0e2ec711f976102,0x7cc40838eb00b810e4,0xe4e00263823e110e4c,0x4c4042a43938014880,0xf97c0871f200bcc10e,0x80043832d191ef0438,0x801011c7c802f51c7c,0xc47041a63cc10e4c7c,0x1070419e60090e0834,0x5ee38f900a07041a63,0xef1c7cfa1d80f900,0x90ef1c98f94574c5d8,0x1252439382f91c98f,0x88d6e5d8]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 48 522 [0x5a6823aab5d6ca217e,0x44f30424fb6bebf3d1,0x637b35045366297dae,0xe2a445b1d20cdec948,0x29296c348bb07c10eb,0x4e6965af7a9296bf58,1]) (by decide+kernel)
def stopd6_22:=stops 40 [0x503fa39388838becf3,0x4a9e402c54049800,0x925d0009513f3c876c,0x25481e4f836cba009,0x254224401704a9e40,0x6400254abc22449960,0x825422600025491422,0x89800095041132008,0x4c0004a84488004a82,0x65e10fa0012a10c24,0xdb08750032f0411380,0xc14e5d007c14e7d440,0xa7048c000a720d92a7,0xa0014e082365a002e0,0x40a70875008814e112,0x15e5d8010f0a708954,0x8eb9f415e3af80db7c,0xe1225dbe1d72ec005e,0x208f90015fa0127015,0xb65d86685797615e12,0xaf3ac3642bcbb008,0x4cd2cdd0]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 43 526 [0xebadca15b955963e41,0x4ebf4195596a8462e4,0x1c544a92a9084550aa,0xb556ebc10eb8c42]) (by decide+kernel)
def stopd6_23:=stops 40 [0xd800834a75be08d8eb,0x4ba0074610eb0099e4,0x1b2540044481e4f82e,0x7c5dbe20d8eb0017a4,0xdf35c9761def8bb087,0x8bb7c9a25dbe45d2e,0xd7600bb0040694eb7c,0x9a608223200e8c81d6,0x208ac00503ee113800,0x42c02ea4091a00ba90,0xfa00b844cdb0079702,0xac054041132004be08,0x97c1044e02442363,0xa80822700097c11f0,0xaa08227002a0208980,0xb2d000f68041168003,0x93c0826e4a40680411,0x6a8208948488208d92,0x41a54a47bc1043a402,0xc01c3cdaf401760010,0xed]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 38 534 [0x47031045d6a8b5dd36,0x151c0c41208455d6b3,0x62ffaaef82af822ef9,0xfbcefbcacb4f8]) (by decide+kernel)
def stopd6_24:=stops 40 [0x1044d0b3b70060eb,0xe11230010e39e79b0,0x2a75c40870875ba001,0x6c75801cf6c7580084,0x2ec0066e8089c06c84,0x1a75800854275806bf,0x325cc43b30875c4082,0xb1192ec4647ccbbf42,0x8c9309d7b8984bb1c,0xe2325d88c9309a3ac6,0x5c84c5588c98b97633,0x5801d79075803b9207,0x2f11edf482ac03e907,0x19b0148fa0ab0150f2,0x1501744c807ea40938,0xa9d0f20df0148fa0,0xc9f52047d00263047d,0xa004c640fa01501104,0x48ba7d4881f40098cb,0x7d]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 41 540 [0x7084428fb957682212,0xe20894aa91a3899ffd,0x9496f0465f21a25422,0x64b2ecef32ede78844,0x6292d254c]) (by decide+kernel)
def stopd6_25:=stops 40 [0x402a103e802ea4411a,0x879008550fa015081e,0x713201501144c8042a,0x2402a0ca824c805404,0xa82c209324d7015012,0xf13e8054161048900,0x9024e00184823e8052,0xe8207d3ed008fa016a,0x1f683e9f68207d0ab,0x2540075481f4fb4174,0x74034106c95003da08,0x4fa01db4024e07bf41,0xd1a01a0694fa010875,0xc00d02027d00d00832,0xebd00931f403d68049,0xd8eb7c1225d9e21b8,0x8823e4244404bb0912,0x225d8488ecb63afd04,0xb3848977e8244b9f41,0x562598]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 59 545 [0x81044c382232508942,0xbf79c1138e0894f044,0x11496ebd2d22a84504,0x4aaa45555d1108a816,0xc608a04552cb788454,0xc1159ac22b35f9f5d4,0xc733332cccb6bcb0f9,0x967d0458332c73b332]) (by decide+kernel)
def stopd6_26:=stops 40 [0x2ed3640176f824cbb,0x9310ab0016e79a6d8,0xb0df0011a7980087fc,0x1763dfd0bb0df01c0e,0x1f402d046824c4235f,0x200b82e41234f82e41,0xabae046d8011104413,0xc225f103ad73e046d8,0x558017d2075be1012e,0x401763de40ab002fa,0x159823e53740143cdb,0xbb047c802b33313e40,0x13e80043da0498803,0xec07a0a7049c000bd1,0x114bb00d8a5d806c32,0x7fc0123e47fd317601,0xbb009be5d8ffc42ec,0xdd983ac0364976d8e0,0x884ca55806cb2ec01]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 40 469 [0x5a200dafafe217e2d7,0x99608b808b408b8084,0x7608c008bc26182210,0x8c4f338460045e789,0x956084582a2c21181e,0x972e3f2e5a7c]) (by decide+kernel)
def stopd6_27:=stops 40 [0x89989a1600acc34cf3,0x7600ef444cd216c000,0x10e79c411326db3401,0x9f211e0021cf325700,0x21c9068a6200926f,0x47c8c4a62ec0367976,0x2a0f9883125d801892,0x20d380049b44f90031,0x4845c20d310028248,0x603f0659b642278bb0,0x3e823c01e3ad11c017,0xdfa0a7c07d000a7101,0x4632ec07ef47cfa7c5,0x1ba01e8eb0d9f45d80,0x8eb008ca5dac0d96c7,0xf411e01b1d61b253ed,0xc05a10b3ac01918fb9,0x5d80d05367d369802e,0x80bb0168334f90cd7c,0x59cc9701b6423]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 46 562 [0xb8f97a961127c7c629,0xea58482ba307c10ebc,0x999d3cab547831e2d6,0xf475b1d8d62acd6b3b,0x31aab475356abbb2aa,0xad4eb5eb9cedaf2ea5,28]) (by decide+kernel)
def stopd6_28:=stops 40 [0x941f369317612e98bb,0xc036a97689200bb016,0x98bb00db25d806d72e,0x3c01859f401b6cbbfc,0x8f09d0079806dd2ec2,0x8f6e9315601b7cbb0,0x7d1cc8f61fe1fa5db7,0x1763a298bb001de17a,0xc5587785ea63e83f53,0xa4d315673698bb6e34,0x24a1a27d233a62ec,0x27248f20027248fa,0x4a4845d380053248fa,0x8f80024a4834538002,0x5380027248f0002724,0x824834538002824843,0xca48f90053248f8002,0xd248f900dce48f900d,0x49bacf900d]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 66 482 [0x23d81e63c0f29ae49f,0x4d1f081008d407a0d7,0xc1ec35eb840a03d611,0x7bcd707b84f83da27,0x601f2086607c4d7d7,0x61c10846c3b5c1f302,0x46e046c05d2c208023,0x84239032e584700658,0x842380239032c23925,0xa46c11a12d236e70]) (by decide+kernel)
def stopd6_29:=stops 40 [0xdbb6217710504434fa,0x7d00509c27d446ef2e,0x7d005048e79005048e,0x8cf250f8bb19d003fa,0x4306b8c6590d701d93,0xc4c8c1ae3313235d96,0x39d95c34738c6570e7,0x2b4f674c8d1ce31d32,0x91eb9990569e61e6c8,0x14929d827291e303f5,0x76f30b323dbc46f24d,0xf52530b325c2cc9449,0xc7acc1dc0f50d59808,0xc7b0f6821c7a8ad821,0x51ca7147b8538c4e70,0x2e12a5b84d92296ee8,0x4ddc29c26c254c1ce5,0xb7a8ad9761368b25b8,0x2b62225b]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 55 570 [0x7047c118f947fde0cb,0x170c2972c176b9b6de,0x60c5930a59b16ac5b3,0x98af63b22b99c457b1,0x627dbcf70cdc22312a,0xd6745255897626194c,0x61489622988b623188,0x806219887]) (by decide+kernel)
def stopd6_30:=stops 40 [0x72dc37e616e33330b7,0xa9808f5981e25bcc0b,0x96e5ff50b79832a5bd,0xcc4612de6642de622f,0xccb85be2985bda985a,0x81ce2b61265bba985b,0xb72dc7b7a16e1be1b,0x560e496e60390b7301,0x32dc724a16f694063d,0xf431ec11e6065bba30,0xb72d7307e863cc3cc3,0x48a2d4efc264a70e10,0x2354f07612edee3da7,0xe46f469d85b8d78458,0xa41443a72910922d5b,0x1dc7e440cb7267b853,0x9d628b56fb]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 47 449 [0x47a038c038a1a0e209,0x60683961d8390038e0,0xc0e707d31d4c0e680e,0x3a803a203a0039e1d4,0x683ae047c03ac047c0,0x3011f80f200f180ec0,0xf500f480f3811f80f,0xaa0f6011e00f6011d8,0xffaa17bf81fc29]) (by decide+kernel)
def stopd6_31:=stops 40 [0x1461208f50df1548f5,0x144d3d0f125d15c0f5,0x4bb7e96a3f220608f5,0x17428e708f146167a8,0x2778a3cd3b42b4b71b,0xf550e025ab7f922d73,0xbd2c66648f92c27248,0x6922f5c0c916a8d648,0xc52cf0c8f508de5ea3,0x52450411154710952d,0x44214e12a62210e709,0xa7048e23984a8439cc,0x112079382842ad7520,0x4a82e456c444f61571,0xd50104454ad42f4836,0xca820892aea808d75,0xa7891f50584104456a,0x66ea16e78ae0e5f044,0x3d837ea16ffaa023d4,0xbaa1035ea05e90]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 39 510 [0x20b3b2be0800499952,0x83408412041078210,0x21202110d08400838,0x8589424002150213,0x1021a0d08640860090,0x21d1d0904086c3424,0x89497c21f021e]) (by decide+kernel)
def stopd6_32:=stops 29 [0x23d51dea16e8eb50b7,0x411ae47b5011eb6aa0,0x246970888235c58465,0x5c8888245855d705c8,0x104413217d0b92b970,0x23545f42f4ae15711,0xc24ab11517d2ac40d7,0xc804b708f47b2dc5f5,0xdd3cc7e2010fd2ddc2,0xe8fa27248f51390d12,0xfe48bd4f3245e27a8e,0x20d13e44e490689ea8,0xddc347e4f5245a9999,0x1c3c7719d2472]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 24 550 [0x45c048211a411e849,0x21011681210121076b,0x42370236023511fc1,0x1e08e8084720470]) (by decide+kernel)
def stop_d_6:=(((((stopd6_0 ++ stopd6_1) ++ (stopd6_2 ++ stopd6_3)) ++ ((stopd6_4 ++ stopd6_5) ++ (stopd6_6 ++ stopd6_7))) ++ (((stopd6_8 ++ stopd6_9) ++ (stopd6_10 ++ stopd6_11)) ++ ((stopd6_12 ++ stopd6_13) ++ (stopd6_14 ++ stopd6_15)))) ++ ((((stopd6_16 ++ stopd6_17) ++ (stopd6_18 ++ stopd6_19)) ++ ((stopd6_20 ++ stopd6_21) ++ (stopd6_22 ++ stopd6_23))) ++ (((stopd6_24 ++ stopd6_25) ++ (stopd6_26 ++ stopd6_27)) ++ ((stopd6_28 ++ stopd6_29) ++ (stopd6_30 ++ (stopd6_31 ++ stopd6_32))))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 stopl6_1) (LevelN_append stopl6_2 stopl6_3)) (LevelN_append (LevelN_append stopl6_4 stopl6_5) (LevelN_append stopl6_6 stopl6_7))) (LevelN_append (LevelN_append (LevelN_append stopl6_8 stopl6_9) (LevelN_append stopl6_10 stopl6_11)) (LevelN_append (LevelN_append stopl6_12 stopl6_13) (LevelN_append stopl6_14 stopl6_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_16 stopl6_17) (LevelN_append stopl6_18 stopl6_19)) (LevelN_append (LevelN_append stopl6_20 stopl6_21) (LevelN_append stopl6_22 stopl6_23))) (LevelN_append (LevelN_append (LevelN_append stopl6_24 stopl6_25) (LevelN_append stopl6_26 stopl6_27)) (LevelN_append (LevelN_append stopl6_28 stopl6_29) (LevelN_append stopl6_30 (LevelN_append stopl6_31 stopl6_32))))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:1309=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 280 280 1309 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=1309) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x605828cfb185828cfb,0x2c14668fb2c14660fb,0xc28c2103ec28c2c4b3,0x10f90a35c5d851902e,0x60eb6014610eb0a304,0x103ec28c34cb30a308,0x41465d851c22ec28c1,0x2edd051976147e0b9c,0xc5acb30a3245c85192,0xa0a3ec5d851a82ec28,0x43e0034087d2400d0f,0x6808fa9c01a1f40113,0x340833c8034047c00,0xfa00d1b1f400f343e8,0x343e8034c07d0094d0,0x6860fa6001a1f4300,0xde91a023f4034347d0,0x102d0bf48d0c1]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 181 280 [0x7f987ce9a68a4e9deb,0x2e87c134d0bd0f9970,0xc832e58442ef3bc174,0xafe52cb5fc932e5747,0x590b5fe525fc85ca94,0x5fda371e4a5bc655fe,0x1952bf925294a6548b,0x59694afe52e232a52b,0xb88afff1953d125fca,0x32274894b25fe57894,0x49dd891a2749294d17,0xc45b4b96bfcc7a2499,0xccaea4b5257f554165,0x6ba7a4e4ea57fd7afe,0x3a52e59aa5fd8536af,0x8dd1fa61412519e939,0x14e7344e68d8fafe5a,0xb7f5845d7]) (by decide+kernel)
def stopd7_1:=stops 40 [0x410fd5cd0bf6840bf,0xad02183bd8340877b4,0x85fa26868fd1889a1f,0xa90208bd84d0bf13b6,0xfd680881fa156d011e,0x47eb405c0fd0896808,0x8d1fa31a023f61340,0xbbcd0bf0f318d0fe68,0x4245eb4245fe618d0f,0x6685fa8685ea8685fb,0x11236608ed711045ef,0xe9ee66a578d98b594e,0x7130c52dd806299a99,0x5b8629a33cadd3e4af,0xb12dce9c7f4856e579,0xc527c2043149f0c50,0xe2a3fb00c50867ae]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 87 285 [0xa41550d5705544cdc5,0x563c51f2474affadd4,0xaa4dc504a467fb6281,0x5034ec504acf025402,0x4cc04b404b0055805,0xee41471d141340ec5,0x52c0ba0a39ac5e60a3,0xe053c053096bfdbe10,0xf7820a900a80bfc7fd,0x55c7bf81581182ae23,0x2b9b1cbfcfc0ac0f70,0x14617bd3]) (by decide+kernel)
def stopd7_2:=stops 40 [0x7dc6c7f7191fdc5c7f,0x497c18a2d64be20c52,0x249305f302492f8612,0x630e420225849268be,0x3f390d097dc8404309,0x3d4fae5d841f9c8412,0x2409c0011b8fa0020,0x84180fa3c2101f4004,0x21027430008409d0,0x80d27400420309d30,0x160021380020e5d001,0x600213a2c004024e12,0x10613a60580084e861,0x424ba2c0041a4e8b00,0x1e1095240020127000,0x589e400cdc41f4900,0x107d240020c254004,0x6725d00339087d0408,0x10103d53a00]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 148 345 [0x6e0febcce066797c7e,0x7d4c2e0a3f32293a14,0xcc8a32f89328421108,0xf82328c5d2f1465664,0x24ba471276232979d4,0x99492996a2977c9765,0x749a3cde3ccb94932f,0x8f9529532c9e216552,0x7a52d57b988559711a,0xab9979ffe247b32cb9,0x50fdd7b952c8b54638,0x5cf6251c75e1887ef6,0xb89547b2e2d42391c5,46]) (by decide+kernel)
def stopd7_3:=stops 40 [0x808413a0015e20fa,0x2020daa74004103e8,0x402089c005c20fa0,0xf080895003c202274,0x508089d001011b2540,0x8089d001013027402,0x4309d3000202254300,0x109c001010c2540040,0x9c004421b27000f22,0x9c0c00884270025221,0x83e800b19740110834,0x83e80080d33c8019d8,0x32e800d1823e84ec00,0x441f400402dc9d001a,0xe09d00100882740024,0x93a010841f400402,0x93a00201364e801e1,0x93a18004024e804a10,0x4e000d1823e0008046,0x91100938002016e,0x2ac008049c]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 234 385 [0xe83e27492f428f949d,0x7bb2b9f987ce24ea4a,0x24f0a208554f3f24ff,0x57e2daa5e13ffc5cd5,0x75cfcf8a2717a13fd9,0x5ede946a3285d0ba9e,0x510c6a32bdf3a12f0c,0x8799c4ad792128905e,0xf8f34f3ea83f0fbc4e,0xcb29065f9479304bc1,0xfe52a197b2a93bf2b9,0x2c3dd659f3e7a4caac,0x6ba8b955df2b9cbe1f,0x2752f7d2f949df3ae1,0x826e7fc1f2a9e7cfc1,0x2abd3a9ef37325acbc,0xe29f13a56a4d4ca3d5,0x4fff7367e75d2f4829,0xea55f27c2c3e58f327,0xfde66444b17edcfe66,0x18a5f13327aa914c4c,0x27a447b0b2319946]) (by decide+kernel)
def stopd7_4:=stops 40 [0x201104e000805d138,0x2e09c044801009380,0x1069c0084201270004,0x93800784024e000804,0x3801284024e000804d,0x402289c050801009,0x8049c001008e270,0x101069d001008d2703,0xc274c00080834e8600,0x10106693a002020c,0x1e101ea9d1e380107d,0xc441f400f083c94e80,0x7841f40040659f4007,0x841c4e801e10513a94,0x41a4a86003c212a007,0x7a107c00f420fa0078,0x21b603e861c0083e80,0x86c95001071b274,0x942372747960041f43,0x10b3e804a1079a9d00,0x713a01284144e8008,0x4a1]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 257 440 [0x22cee6e74fa5d89255,0xdeb1a6545e5492ccb6,0x898688f924bb1ffcfc,0xa9142d29e31fecaacc,0xff89a64f9b9c3ea891,0x8b265a5f1fea9132dc,0x799d5896af18a2619e,0xb127d294bd9549763,0x33be664d3444bd4a7,0xb4f885f89eb2a932c7,0xcd0ff1255465934648,0x332859406e7e3fc59e,0x73e1f2aca8cc7fb2a9,0x40d2f32419e942ca33,0x8c52924a069428bb11,0xba513051b694a36f1e,0x5131f8d2e52751f2bd,0xa289a524119dbf902c,0x915fe8a2643188a533,0xdcc9748e8697294b2f,0x8162958e7695232f71,0x58a56948fd6965f5e8,0xb3da3cc4e29bd06520,0x4bda3cdd13d2094a52,0xfeedfced3ea2a590e6,0x4a5a545430c56287b6,0x56c8034a74b25d270c,0x4bcecbe566ecbd70d1,0x5ba9b1456b38912629,0xfb648ca431409a]) (by decide+kernel)
def stopd7_5:=stops 40 [0x19a20f80019a20fa,0x829813a17f0020fa,0xd003cf107d0031f2e8,0xfa0026a5d0ee80107,0x289d620020fa002ce2,0x65d001050c27430008,0xfd107d0011e0f8009f,0x2b25d15c80107d004,0x3a0020fa001b220fa0,0x1070d27430008389d,0x18004104eaf00107d0,0xd001098fa0ff1820fa,0xad4e84262e86084c7,0x4123e800d097430008,0x8820fa002091f000,0x7d00102d67944105d,0x3c41f4014083e00281,0x2ca20fa01d841f4004,0x20e08bd00]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 268 409 [0xf325ad4ccd3618f8a5,0x5bb4bc1f501f41ef81,0x1f525bb7f18b7aab4,0x7340fc92607dc741f6,0x960ef0e073c51d83f0,0x81f901f801f601f125,0x283f603a003f44b51d,0x5960e8893328ec0fb9,0x9299cd2c9c1f801fc3,0xc6d2c1f901fe35e0fe,0xc0e90a3b43e1f2f879,0xf17f07c807a8941df1,0x808080451d820001f,0x1eb25080c0780074c,0x205020412b651d81ee,0x3c26bc20601e001d40,0x383fe0410040e03d80,0x1384124a653040e1,0x828a75ccd860820084,0xd020c03e082c725a0,0x41c4a1060ed2a45d82,0xd1a70420041e6ffbf8,0xe856bbf83ac27db56b,0x1091bf842227c20d35,0xe93e10a810a1ae1098,0x4075406b0067c24953,0x7042e730858082407f,0xe1088107083b4b081c,0x3df3a5c3c219021811,0x2da81d71ecbc2929ad,0x868f4b474d2a7d73b8,0xe7543fdf2f086c9610,0x4da87a56d2f07607b2,0x4b181d925b899d05b5,0x247cb47410e019b50f,0x6d7b9e5f0f08747b2f,0x9b9b2d2be31f474cea,0x3e10f810f1e9950f4e,0x66303fc03b44bc2202,0x69c9741e77134a974,0xa55190de0788e6ab3a,0x31a17ce654ce]) (by decide+kernel)
def stopd7_6:=stops 40 [0x82fd808397e3041cbf,0x610612d107345f8839,0xd1823f4204b083f521,0xef16107ea7f962fcb0,0x83f4b08247e961a12f,0xe3a3f8849d397e5940,0x27a884982bc424117a,0x85b84088046e880416,0x40fb0b91040fe4830,0x2021fa90a10bf1151,0xfd708046eae1008fd5,0x117e63208b71634892,0x60ba1fbd84023f4c6c,0x2ac4703f4c64116a34,0xea45822f466c4023f4,0xe84488e87e86f88047,0x2172201104f0474e07,0x804411d1151008827,23]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 117 365 [0x11068a1108e91badd2,0xef591b2c52e65e3521,0x40dca05d8343adc5cc,0x3a0bc81111e05dc088,0xf0f02f62be960bd01f,0xa82fc20ae7e05f405,0xc300f97f5830c3a0c0,0xef031e031a0418c020,0x8a83400320264c7e83,0x6841a7020d306fc0d0,0xea341ae05162c1ad3c,0x83704dfc0db86836a1,0x4506ecf03746d900c6,0x6f4088c741bc08463,0x40211180de81120eeb,0xe09e4c9822]) (by decide+kernel)
def stopd7_7:=stops 40 [0xfa53a2011ea63608bd,0x13f4c7c117a2010fa9,0x8047e89a822f44020f,0xdd08047e8ac822f710,0x50fd135305f8c1352f,0x2b268bf182b25fa810,0x5e847ba107eb8f8fe,0x834778c7420ef08f1,0x880ad3f83cc4103f9d,0xfbcc2081f639a3f879,0x97630904bfcc202b4,0xa27e88245767e0d0b9,0x207e8cea8107e88241,0xc436e5ba80942dd408,0x31fc6dc917ae86dcb7,0xcf90a0923f1c947f72,0x717618e40bb0c70b12,0x31d]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 104 453 [0x822501cd01cc122c3e,0xce6073c9b8b07383b9,0xb6d9a107489bf81d10,0x98d79d8a0fc00ea066,0x1fe0de6089807e408,0xed8d59608003b141ff,0x526e113897b040825,0x407a3040e1d2c6c7c2,0x3673a2845004183a10,0x7bbac20a1dcc20e13,0x19bec77ac508a40830,0x4520450042c041c03c,0x822b022a032c28f9b8,0x821f022c3c10d812b5,0x308b40f82108800b3f,0x150a365d2ff]) (by decide+kernel)
def stopd7_8:=stops 40 [0x6018e10eb0c70410f9,0xc31c34cb30c70860eb,0xe0b9c418e5d863c22e,0xbb7271edd06397618f,0x7291ec31c917218e48,0x5d863a82ec31c5acb3,0x8f54858214f50c7ec,0x60ef4810a08fd2c10a,0x902fc204214bf4810a,0x850410fd0855c5f842,0x850860ef6010a10ef0,0x854468fd1810a88fd0,0xa842c22fc4ec214bf0,0xe84282207e84282e87,0x8505c0fd089085047,0x850450f50858408fd,0x1810a08fd0850470f5,0xef88214b70850468fd,0x30214a1]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 80 558 [0xdf4f5f7f47e468d5e7,0xb7cc1e7f7bdf7879f,0xec8ddcfa30c7dcb647,0x7ac234e991b1f351b9,0x3bd611355dc42baae7,0x222ba2a3563ee35b96,0x9a6d1cd8c4d15d351c,0xd357a669d8a8c59de9,0x762]) (by decide+kernel)
def stopd7_9:=stops 40 [0x7ee8214b70852860f7,0x22ff30c0853eef0429,0x10aa0bf085245e8429,0x257842f62fc215417a,0x1043744a42c4b7487a,0x5cb4b712972b2f44a4,0xd02f9cc47f72f1fc4a,0x500b13d5512a07e10d,0xb81503742041503741,0xd733045ed20540a278,0xd19b0540fd0aba1c0f,0x17a53a0a81eae6a08b,0x4a0a5e822a32f540c1,0x3f4a8cc17e30a8cbf0,0x9503f023e817aa2814,0x7371dd40fed03f0494,0x3245a8a9922ddce477,21]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 62 560 [0xae6dced365c6c91923,0x9371f36ddb5bf2f936,0x82e845962d3f3a98c7,0x17dcba5109b389b361,0x12d7ba28a8dd17e545,0x15f44434c6251361]) (by decide+kernel)
def stopd7_10:=stops 40 [0x70790a9a82ddcec77,0xe021f4900383e8b0,0x3c8038047d4e00e0fa,0xc1e401c143c8284038,0xe0fa00e0e1e417e01,0x1c183e9800707d0c0,0x7b8c2ce0f700e0d1f4,0xd1ee59c183dd81670,0xfd5ce0bf7040bf2ce,0x2183bd8380877b8041,0xc16b89c16f09c17ee0,0x917ae0917ee9c16ee3,0xc1e5d9c17ea1c17ee0,0xc1e401c1579e4a0e01,0xc1e401c0b09e4a1201,0x7079007010f24801,0x1c023ca7]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 134 563 [0x46556524a655654a65,0xe2e7a5ccfb27117c92,0xcba58592d6239127e6,0x8b5ecbb527a9688722,0xb74957c42e29731f8f,0x214691a35d2148d1de,0x6e391d89aee8fc4ec5,0x8562e78c4662ef23d4,0xc518f9c5624ae15708,0xbc93957173ea24e67d,0xaf24e5493cb2414bda,0x2cd97b28be4bcd1266,0x3d58f]) (by decide+kernel)
def stopd7_11:=stops 40 [0x3c980070790c00e0f2,0xee0b700e0d1e401c18,0xf749b1ddc24c96e92,0xaae705bb8205bb8084,0xc1cec1c0439dc02087,0xee01103dd274777010,0xab8245ba4f8ef09c16,0xff6705ba8705bb8245,0x9e8feb86049f50b044,0x9d0c2c015274e7e3fb,0xd1600a8c274c0b0054,0x541072705802a349,0xc00a87274015021c9c,0x5438c274c002a1c9d0,0xa0151e40150e349d00,0x42421f40150589e413,0x2a207d005410827400,0]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 169 563 [0x2c8212a1a849813973,0x7025639093c095465d,0x6bcbc12c8ed4258025,0x4092096410968704a0,0x773092c0f9d0928092,0x135c1093409300fa5f,0x25002127816424e3c,0x77825302523c174251,0x5d5c2460212b0e0954,0x11ff04b204ae048e05,0x79939c557bcbb8212d,0x84b84b28b2f55096c7,0xfb5e31565097809740,0x4c004be4b9432c22a,0xe04c64a65304c404c2,0x2f84ee3258584c804b,0x813312dc64304ca3a1,0x9a474a13401338130,0xc6609a8704c46bcc76,0x8426b157b092874b2c,0x4dc04da04d84b7b07,0x13801258109acf04de,0xf7987ce09c809c4594,0x12f812604]) (by decide+kernel)
def stopd7_12:=stops 40 [0x401502089c005ca8fa,0x150430953000a8225,0x150699e41ae0151e4,0x540882740058c11f4,0x64015643e8042547d0,0xcf800a1a5d2c00a8e2,0x151f400ca4ba00a846,0x55c3e9e00545132c40,0x4015783e0028797401,0x3174e802a3e8019397,0x15123e8010d974a9,0xa8f288a8ba00a891f,0xa8fa00a85acf21b90,0x9e9962fc076547d005,0xc7e965448fd2c4365f,0x10725ab950e3f55101,0x871faa820e3096b054,0xa638bf84a871fa2c60,7]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 129 568 [0xeb04d82a1300126841,0x23c212705e09cc0aa5,0x304da04e804c2049e1,0x11d284c404a017825f,0x98c672ff04ea2acc25,0x13a8109dc09d809cc0,0x641c12985e09483ffc,0xf2104f233e13c0e942,0xa05bf904f073c9d284,0x4b805c132812d9ae12,0x12b048f65c8f084cc0,0xf60427a11e133812e8,0xe0212c04e9b04ae104,0xc13e0e942740268025,0x732134812c852ff3c2,0x7735426a025a091e1,0xc25f025d259382e097,0x4c6782620261026025,0x264318]) (by decide+kernel)
def stopd7_13:=stops 40 [0x8fd544871fa43638bf,0x4902ffb2a1c7ea8543,0x484307788482087e88,0xfa39a40bf1cd085f88,0x22fc58c817e2c60821,0xb0c9cb7511385b8e68,0xd0c7f7411fde19496e,0x5121173f55122bd3f1,0x4777451dd5120d13f5,0x7991f4019203e128,0x3e804a647d0064d8fa,0x450f2580191e401960,0x191c3c9e006479006,0x7d3000c8fa180191f4,0x7a9f40191a3e803230,0x48138001b71f40030,0xc8301f4783203e8006,0]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 219 614 [0x4d247e2d12bc5a572,0x4084d80426b3ce84d4,0x430fa5fe61370109b,0x4ec7827502e84e604e,0x13e8ea82684f204f00,0x13d8828ee19613d0ae,0x50004fe04fc4a13e0,0xe8508050605040502,0x4381431e0a140ca13f,0x214581450144814401,0xe051c051a6a1461e94,0x50e0520042853d2851,0xb8526065f052405220,0x580a5494294028d35d,0xe5a14c0e3b414b810a,0x2940291250851004f,0xe0a700a6c9429a0299,0x5005ae0a782d414e9,0x29f3c1490147128512,0x3a14284e1409cc2a00,0x140548054605440542,0x602a6197054a051e05,0x10f829f029c0299029,0xaa40aa09614101538,0xdc1558ef99779d0aa8,0x9a029735e1418f46fc,0x20f56f9b82ac1d0842,0xbe0a800a740a2c9614,0x5c0de5f6bb42ad250d,0x116d5e758560055e05,0x815a015992f82b202b,0x9f80ab8d615b015a,0x5720570056e4be0ad,0x2bc25db85767b58574,0]) (by decide+kernel)
def stopd7_14:=stops 40 [0x1901c4c8006405132,0x3204e86000c813a0,0x901a4e800640613a60,0x3364c8b003c1932001,0x604c8b009419322c00,0x18f21df0018f22c003,0x64c861600193218300,0x4c8b000c6132605800,0xf2001aa18f22c0031a,0xc80060439300011618,0x80061cd932007830e4,0x61d8132012830e4c,0xc3932180030e4c8,0x61c693200187184c98,0x1e0c95001472e800,0x7800326400cdc31f49,0x18c25490006389924,0x9b087d040800c7d240,0x15e18fa001365d000,0x827e99000c104f5320,0x3103e80060]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 262 701 [0x188bea97a2379ad895,0x45f5745e8ded94862d,0x5955a25abdae7e68c,0xeaf92eb3292797d4e9,0xa197230a82a96b0a86,0xab72fa7060ca533314,0x90b2aa453adde65294,0x2a8dc9df32aadeb752,0xc9949c53794824e254,0x524a7ee9f6b4c445a7,0x4bc52cb4a7c4148ec6,0xfae2528c54a9a893ad,0x915bd48252f9e24188,0x927593b71d8f32d44e,0xa94edd977a587cf1c8,0xddeebf993a5aff075b,0xa5b414f7993a174b08,0x4cbc84b1efb3789517,0x6294946597ace32a59,0xd21d78f65c5af348f9,0x6cb928b8951bebb49e,0x4932b21d6494a53285,0xe61948d12b291a27b5,0x5cd972752]) (by decide+kernel)
def stopd7_15:=stops 40 [0x400302089c005c18fa,0x3046c95003c18225,0x608990094182274,0x60899000c10a264b,0x60895000c10e264f0,0x49e5d000c10c254c00,0xc0019320067618fa00,0x18fa9c003144ca72,0xd00985d009808fa13b,0x40024431f400302dc9,0x605d13200181049a6,0x605c13a00181104e80,0x3c181274021063e800,0x4181274003026c9d00,0x8a264b00060499009,0x8e264f00060499000c,0xd27430006049d000c0,0xc7d1e3800c7d000c08,0xc7d000c1967d001f10,0x19225800f064ca51e0,0x16003c]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 284 788 [0xc18e818e02cb927aa1,0xc6c9662196a3ac31e3,0xe34a1d7110c7c0c780,0x862e2a18b0abc42b75,0x2032103202558aa168,0x910863e1244323032,0xc43273c19301928192,0x82527eb0ca40ca0279,0x5dcc329032b032a032,0x32e032d15d61961e6,0x5e4a67f7cfc330032f,0x67e1990198818e0ea8,0xe0cd0564d6d768666,0x5e3ae43363c19a8197,0xce80ce40ce00cdc94,0x33e033d033c033b19,0x804bed61960efdc33f,0x1bbd96df6b73512306,0xa201a18cd50d080d04,0x1d05cb0d149432d3c1,0x1971e0d1c0d18543,0x154de4760d201bca1a,0xcbc0aa1a51ac34916f,0x4b1c51ffe1b868a730,0x6b7834825866073543,0xf5ac3371c1a61e6f54,0x2869a79b561a8b1a5c,0x26b0ce05434f034e3d,0xa8ad9e8636568d2868,0x57ad2fb58672063c35,0xa19d0a866234a7b153,0x90cad8b1b86a206a04,0xac2a1aa81aa01a981a,0x583423350676066406,0x5bd5b9550cf0f60a97,0x580346150d5c0d0c94,0xa6f1bb0df2d067a783,0xad9d502c4e19f0b77e,0xa19a5867e2acaa1ac9,0x63448346cd2cdf5b2a,0xd01a68c288f68f9b7f,0xc27afacf4473488c1a,0x35c035b31f2e3e50d6,0]) (by decide+kernel)
def stopd7_16:=stops 40 [0x800f064c801e0c5132,0xf064a801e0c71327,0x3d063e801e0c692a18,0xcdb01f430e0031f40,0x8003364c96000cd922,0x3364a800638d9327,0xa0db93a3cb0018fa18,0x25064c800610b3e804,0x5064c804a0c5132580,0x863e804a0c71327802,0x604c85fc0063e80066,0x63c800629813258003,0x3264003643c825c00,0x31e4b000630990c580,0x62899620018f20168,0xc79000c50c264300,0x64c8006b8790738,0xf063c9e000c693218f,0xc7132740031e403,0xe0018fa0018e1a4c86,5]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 265 861 [0x4cb8f2998d5699da52,0x6565893ca76359a6c6,0xeda5949fe28a66355a,0xe1d74d377a2958d469,0x3b248d3d648576a966,0xddbf93aef44d31aad4,0x51a8d4430c56f006df,0x44b0362948238f94bb,0xb0d3db48a365a6464a,0x2cdf5cbaccaf744fb1,0xbdd1b0c545b7b5e1ed,0xdb1b2d3db624c5d194,0xb2d3a3626c528c71e5,0x7f6a59bfb5d4ac5db1,0x58b1b2d45310ddeb2b,0x71662b894acbb7ffb4,0x9a95c59b1b6d343114,0x64915256d571048f55,0x91a3148a9eca6fb3ad,0x696bca252b44e06274,0x86ad4b98a237789c2d,0x998f46509ba494e475,0xb49ea5917ac71360ec,0xe46ac98624e914b2e4,0x14562f4ac867133ef4,0x9c1452dd7e9e54a72b,0xa9abf44033d94e56b5,0xdd6946f06294e66274,0xb0d3dab5326189ccd2,0xdb1764f8c51da952d3,0x7d64a215b2d24c7639,0x862e68a5daf434a689,0xc3168b8b9ef4eb6aed,0xe2e675b594]) (by decide+kernel)
def stopd7_17:=stops 40 [0xd000c98fa0ff1818fa,0x64c83262e86064c7,0xba18003056a64304dc,0xc48f8001891f40069c,0xea2062e80440c7d000,0x1f40043c31f4014063,0x8cf8002ca18fa01d83,0x8cfa001c608f848003,0x60fa600038cfa18003,0xacfa001c668fa001c6,0x32e8058ac093801584,0x4b210fa3d5ac5d0051,0xa015881f400964ba00,0x7401156089c005d58f,0x402b02089c00ac0822,0x2b043095300158225,0xe82d40563aab08c974,0x54ba015a41d402b483,0x74c11f4014]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 186 673 [0xff7f0e34942f00a1e6,0x8165815f9ae4e0e38d,0xe05e416ffa8dd3e178,0x6fae1c89bf8720071,0x816605bf872627c392,0x81bf01bb81ac9ae179,0x1e4a1ca044e1c581c1,0x91c1ca81ba81c08c87,0xe400e342849837c038,0xf425859a05827b1e10,0xe58093de864863c2,0xc05846dc2a83dee0b0,0x1ef0e5c0f82f525859,0xf7c1cd1b70e64961cc,0x2c002a9237627e3fde,0x864a05ec059e058604,0x39b0215511bb6de5,0xe93c32631e17b92c2d,0x858a0dc39c3d22363d,0xe06f03990b100be08f,0x168816201558eb306f,0xca873a049e193817c8,0xb3705f4058c05583a2,0x993b2f45b3e7c1cf0a,0x3a103a0032d90e7cd7,0x3afd7dc1d19e943a20,0x8087c3a503a41ee5b8,0x670e9c0e900e980e9,0xe9cf075233965670ea,0]) (by decide+kernel)
def stopd7_18:=stops 40 [0xd00ac0882740074cba,0xba010ab1f402156049,0x62eb1f00145cbaac98,0xac48f8015891f400,0x563e8028ac7d44ac5d,0x807472ec028c97603b,0xb00055675802ab047c,0x4b6a327d802ab3075,0x6c0012d9b601d24bb0,0x2aa0882720096cd1b,0x3e403a59762aa98bb0,0x9a5dc41552ec00aa92,0x1d3cbb00a0554f900e,0x57a02ec2bd007a9f60,0x1cb407d80403e67d8,0x2401ea9c80dc1ea7d8,0x7ae03ecf200f53ec00,0x1ea5d800a70f53e900,0xf997615e]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 105 938 [0xf7fb8b3fb223148933,0xe3e596de5cc5c11ba7,0x831f88f8e3b7978f98,0xee612f33973e67087c,0xefe91d73fc25e093ff,0x97b7478597051e9f1b,0x7bbd2f189c65edc28f,0x7b083f5ba1db9a3fe9,0x3ad2995da586485d7b,0xadd18eb765a628ac4e,0x971aa217bbb8423]) (by decide+kernel)
def stopd7_19:=stops 40 [0xf601107a9f20072cbb,0x7600107a9f200107a9,0x23e5d440203cccdd01,0xdc7d807532ec028d8,0x33e80fb091405d848a,0xc068dc7d1e41b8fb00,0x7dbaa80dc7d848ee2e,0x7d80dc3e67d80dceae,0xb8fb0033e5d8019fdc,0xc06e287d9edc5d8009,0x3ccced01760371c3e,0xa3a5d8075b2edd6402,0x4016279a43c80eb3c,0x72017203ec010407d8,0x3acf04407d80041102,0x8812b088301f678220,0x80f900110184ad8000,0x2407d80401a6799e44,4]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 104 347 [0xa1dc05ac3b71d0edc2,0xadd67e67add975caeb,0x7747b587747883b93d,0xbd03bc03bb2efe8790,0xbf35cb770ef877ccc3,0xdd81d981e09ac3c003,0x3c3358c43c23c1de01,0x2ae022e8784783bd0,0xd72855e03f5cb943c3,0x77775ff95d0ac00f10,0x1da81e3010f140ec8e,0x8790078c07623a1e38,0x1e381e292eb0f0c775,0xce87923a8ff07c1e40,0x7a5f166]) (by decide+kernel)
def stopd7_20:=stops 40 [0x203402409c1e0480fb,0xab000902721220901f,0x88204e400241d1390,0x81203e404204813900,0x120389c800480a2727,0xc80a1f67901e49f600,0xac61e40759e4070fb3,0x603ec5fd01767901a3,0x9e7a02ec03ae97680a,0xe5de20080fb0075e5d,0x6565d80f080f900a3,0xbb740101f61b280bb0,0x434bb0080434fb4098,0x802480f9004901f600,0x27d80402d679c4405d,0x80fb004325d804043,0x203a53ec028407c805,0x76407d803a52ec0]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 164 965 [0xabceb0f209998bdadd,0xf2c77ccc3ca2efed8,0xa24c2e50f340f30e65,0xccede0f3c20f38d67f,0xcb0f44983cf3c1e50e,0x30751167a2eee1e80e,0xd72dd4418587a26b0f,0x335a1ed7796f650f48,0xb3334b0f43983d403d,0xea8ecb0f18a1ad3333,0xecc8c8634cad32b4a1,0x429b587ac4a85b4c8c,0x6961eb01e801eb92e5,0xcf0f300f64943d8109,0x6c0f4c0f440f6828cb,0xf744219eebc3dc1d0f,0xe9fdfe6360f500f4c0,0x21ef13130507698d86,0xf981a6060a0cd31338,0xfb208c1ef8f76f2c3e,0x3c9103697db6f2d1f2,0x4d2f33bc1f012f378,0x48ffa5f2eb7a5d697a,0x147cb8d2e3050160f8,0x1ea8]) (by decide+kernel)
def stopd7_21:=stops 40 [0xd2ec03af9762ca80bb,0x1865d80041867c802a,0x30ca1e618780bb3c,0x3000619f60030ce1e6,0x30cc1f6c000619f6,0x29084c9f40030cd1f6,0xbb003525d803b12ec0,0xc9d60026411f200cf4,0xc9f600265b1d600f04,0xc9d600264e1e602504,0x61f400264c1d6c0004,0x39760361569f60085f,0x2bf3ec06c1a93ec018,0x1ed87d802232ec06c,0xf3012b61f6036363ec,0x1a3ec600d87d80d850,0x47c8015481270036,0xba26200502dc9c8d78,0x502209c80140]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 196 363 [0x3e5f6b765961630112,0xb716ef83e303e2018,0x43a1f381f301f281f2,0x3e903e83c1f29287c,0x4943ec1de743eb03ea,0x7cc07c64a1f70e0fb,0x81f39287de07da07d0,0x9707d407e03bcfc1f4,0x50fcc0fc877587e205,0xebd7783f503f41d66,0x25cbadd287d605c1fb,0xfb03fa03f903f803f7,0x5bf21fe9e087f807c3,0x1fe128650ff85b0fe0,0xff81fc81d61ff81ff0,0x8f3840104001d96ce1,0x744041dcf840325100,0x6040501e0fd2ebf6b,0x3bbee620181101c744,0x9e0f88d62041ef05e9,0x9ae5102c1028f4a204,0x82020ef6b061fe0202,0xe0b840c1de620301f1,0xfe82f3f1038103497d,0x8223a20802fc20781,0xa2069e104c104857d5,0x2a3a1f20ce4eb08284,0x3fc40e02a882c08]) (by decide+kernel)
def stopd7_22:=stops 40 [0x785024e400a05c139,0x285024e400a04d9390,0x811c4c400a04513101,0x11a4e4600140939002,0x32cfb003e228fb0028,0xa2899ca3c28fb0028,0xe1495803c28e26600f,0x5a5d803c28d2563001,0x380147d80f428f9006,0x28e364cc536c07d8c,0x4a2ad3ec60014d92b0,0x285144cc00a10b3ec0,0x4b92ec04a14713301,0xbf80147d800cd147c8,0xc40051e600514c0998,0x28a184cc600145133,0x3000a3899ba0028f30,0x7f8c147d801470d266,0x76305263ec00a4c7d8,0x18005056a662931]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 195 1044 [0xe797d656dc6317355d,0x2a65441904183d2882,0x88362a20d194b4a5ab,0x366f08382abab5c658,0x5441d1de0196eb699f,0x5c73d6d7cd5b856559,0x2ca1655a1b083c082e,0xf2bac85841f16563cd,0xcc1a597caab1a61078,0x10020c951061975a9a,0xc432fa4da7b3a21082,0xa39d30846084408304,0xb084408406ba7c4182,0x108c10841090956f9d,0x94c5650c56b1161094,0xc95842733861098f6b,0x307cbaf1d6109c0b1a,0x22dfd2b3e9cce88500,0x410a0969f515993085,0x1b135742c9eb0d610a,0x88544a0f496964f2c4,0x303d79a58858085613,0xc107010b810b44b5d3,0x4e21802178e1094107,0x1804e21892e8ac2178,0x666b88644bc936a6c2,0xbfba92b5f7f7086808,0x86e086c6b886a27c1f,0x10748883f7f4f88700,0x816962178e10c410a8,0x43504323]) (by decide+kernel)
def stopd7_23:=stops 40 [0x8fb002891f2009acbb,0x43e5dc4145d80882,0xd8010f147d805028f9,0x12b002ca28fb007ae5,0x4cc204b003ed216006,0x580043a6630b00087,0x873499960010e61336,0x61a5d807612ecb000,0x7ecfb18007ecfb0,0x3f668fb003f660fb6,0x1600d92b1872c00fb0,0xfb0043a5d802a52ec6,0x262ecb004c7dde2c00,0xb2c0091f2580123ecb,0x507d96885d960110f,0x7632ecb0010f3ecb0,0x176786acbb007b25d8,0xab3ec6001ab3ec6af0,0x18001]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 162 1009 [0x7a595bfef0fadf9641,0x7f8460880010463c1b,0x99fdaff08024b10e4b,0x6e51f67e49bc2159cc,0xf66c201031c95842c1,0xde74237a85654b2060,0x5443b1de15995443a1,0xca21f021e8e10f0759,0x23a220021f977bbaaa,0x8862a21f82210e888,0x97b08802a2228c8888,0x5ad2cb85325ccae38c,0xb2acb9de7413258d2a,0x11811041b88766fe95,0x9fdfd2a6d766da8161,0x88e4b7a1665a7f673a,0x43c3de9434b088900,0x21f0abb87649d8442,0x87649982cc34fcc222,0xf5818894089270ad2f,0x6557266495998ff9d9,0x1d655112c75d979e69,0x9444e044d044c]) (by decide+kernel)
def stopd7_24:=stops 40 [0x35668fb0035660fb,0xd624e00f1d601d94bb,0xe624e0251f624e01b1,0x32eced4017624ef001,0x3075b012700758052,0x9cbb14d007b27d8938,0x251f629a01b1f601d,0x1ed97629ab001e629a,0x8c3808c7d807692ec0,0x251ec9f6300466c95,0x1e6032463cc03b5976,0x64c5d808c98fb01723,0x7d802518f93dd005dc,0x5252ee2462ec0448c,0x900a4e5d8010f8c7d8,0xb18006b4fb0035a08f,0xb0035a60fb60006b4f,0xb001aa08f90035a68f,0x1314b]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 101 1103 [0x7b4b2fded29055549d,0x892ce128a43f28425f,0xbe67295d68ca4acaef,0x33863bf37eecb6310c,0xa572b2b9595d95e3b6,0x859f7fd74f446fbfb8,0x78ec7a3f637c7de1e8,0xd8f18ccfb17897d8c1,0x32bbcf314bcf9942d1,0x64c7b0b2e85b7a6295,0x3129]) (by decide+kernel)
def stopd7_25:=stops 40 [0x7602506a9f60092cbb,0x1167d801972ec01879,0x1167d8008b6c7d803c,0xb347d8c001167d8094,0x8c256900021c9c8008,0x1c7d840801c7da4003,0x41072720170e3ec010,0x38c256c00041c95800,0x8d272300221c9c8008,0x1c7d89d801c7d80443,0xdb939014810e4e0042,0x2620024410e4e40021,0x40022039390ab00087,0x43b82721120010e4e,0x7041a62021021c9c80,0x364e401e0439390008,0xe4e404a04393900087,0x4cc0021c6939180010,0x7041a663000e083,0x833499801c10661336,0xf88e3ec00e0]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 129 723 [0x2330232823212cb4cb,0x8d208d033c846735e4,0x292908ce08c8108d40,0xd84b1f26788d64a423,0xf3962368e88d873f08,0x8de7aa0fba7322370e,0x84703cd07911bc9658,0xdee616788e23bcfc57,0x99e118411c8963fda9,0xe0b707a5a51623a023,0xc4a7f88ea0bf08244b,0x15f05ba08e608de08e,0xb78949846c2594477,0xcf0b7c7c585ca23a1e,0xaf8308f408f22a23c0,0xc448cc1708f7b05c04,0x77985c6496c23d9285,0xfc708fc08fa4a111f0,0x9f0b907ed83e11]) (by decide+kernel)
def stopd7_26:=stops 40 [0x5ca3c38fb003832cfb,0x803c38d2563001e1c9,0xec61c00e3ec07a1c7c,0x7d8c0039b25639b603,0x7c801c2167d8094eda,0x7d8bf801c7d800cd1c,0x63ec3fc60e3eef001c,0x1c98bb183931f60072,0x3ec0121c7c802438fb,0xa071f71071760220e,0x8010f1c7d805038f90,0xec00b28e3ec0761c7d,0xe5d800467e7c805292,0x5a949f667f80bb3c67,0x2566d8076f2ec009,0xc52049c0012b306d8c,0xee25d80b00b727202,0xf9b098bb0019b60f90,0x5160]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 154 1128 [0x9b97611e060d8b906,0x1b84667b02db734b6,0x48002c034b2e8da56,0xf42fecee3d8481047a,0xfcd2f20c24089f4f88,0x359d2a45cbeb4bbeb2,0x6d775bf46d2af8c0fe,0x9da5e69f5e9b876f2f,0x8a7f7f1208727d796f,0xbbb03f7f7447c1786c,0x7dfc485048413e2418,0x2389aebb3408c23583,0x134b65ddb859e23d8,0x890c33ee3ef7b2d9f,0x9f5196efe9847d1746,0x8736ffd34b11f85cd9,0x2011c00ae4d00b33c4,0x111ff3b00347d9fe12,0xf97161b89122de6203,0xffb057067732c23f8c,0xcb2fb5ab2adedca33a,0xe95d1228959dd0fcae,0x3daf]) (by decide+kernel)
def stopd7_27:=stops 40 [0x984e800479a40108eb,0xd84080046d80041627,0xeb09d0078e300ee65,0x7400eb0054e5da4017,0xb3e88fc7b24d005da4,0xa001b627e7d0ed800d,0xa00b836cfa001b640f,0x80012a10f20012a10f,0x6d82089d00441b6113,0xc22540036c1044e000,0xd000db08612a600036,0x14b0014e7d000a7207,0x170539f40029c6d4fa,0x4e082270014ac21f40,0x6c95003c14e112a001,0x4025053844e8005384,0xa708612a600029c225,0xe40fb0015e27e7d800,0x41139003ae10fb0015,0x959e0af0875800af0,0x3ba800af3ec0057843]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 119 381 [0xddc46c0bdcc85abe67,0x1818101809286004b2,0xa236821d1ae1820418,0x4682460b72abc89164,0xf224801123ce624702,0xc200aa246024592f2a,0x10490048f157b12300,0x495049404930492049,0x44940498049704960,0x224b024d024a9c8932,0xd624c1e126ce44970,0x7beff093c731274127,0x9f02e1ba3ac2469e5b,0x7b9127c20dbdfe944,0x108940093c4a1bb894,0xb0ddfc251825102508,0xbd848365b878d09486,0x1285d0]) (by decide+kernel)
def stopd7_28:=stops 40 [0xc00578eb9f601344bb,0x7d804415e7c801d72e,0x5d800af047c800af04,0xbca1f615f80bb3c15e,0x21f2002bce1f6002,0x843ec76c009e9e612e,0xe421f602d043e403bb,0x3f4cc00ae89f9e601d,0x209fb64ac0043841,0x10eb7c10bb00f821f6,0xe206d8a580206d8084,0x7240fa00108364ac02,0xae40bb0017a40fa001,0x8bb7c40bb00f881f62,0xfb010881d6f87b00f,0x6c75803c40eb0010e4,0x21f629600104464010,0x800879805010f900a0,0x297800879a96]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 133 1188 [0x2e3ed8921e598b5aa1,0xdb25620abad946c958,0x10aab7659bae6d693d,0x9210ddda393b11fccd,0x60cb772661aeee6658,0x7ae50cb96508cb2d98,0xc893ad745457127419,0x2004212ce11905b2b6,0xacb9904ad1c7590404,0x5998301166b2e60459,0x46466cc1808b0e2404,0x56d7733cd97b01160,0x679a466cbdb5c08b09,0x32a59ca7515a4a5136,0x6598d4485cfa6cd59e,0x88cd183e20b4ad9ab0,0x15201]) (by decide+kernel)
def stopd7_29:=stops 40 [0xb86d4db13b0010eb,0xb821842c02e041119,0x6c02e047dce00b8db0,0x483ac018b976017023,0x7971d60021d71f6017,0xc6005c6d805cd8eb00,0x4803c8822520171836,0x61ae0021e6011046c9,0x80a40822740020699e,0xf02089580091087d,0x902089c800411b256,0x402089c00a40822700,0x82089c800413727203,0x272001040934e40048,0x44800411290011a082,0xe0822720210208948,0x2364a401e041129001,0x3bd97676e00bb0008,0x21c2144cc0041133ec,0xe112b0010e10e26600,0x300010]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 136 1202 [0x2004204c309d04821f,0x6f044c405f23608404,0x26290e8ec6431b9f22,0x184c6190b827eb642c,0x2112845c4c50eb6c8,0xe7c26202638aca1742,0xdac4c504c92a3e1320,0x84c903ef1d4d8fb1de,0x325132c1328e43ec79,0xccbc226682661ee44c,0x4ce39f9f055989f4d,0xf84d13c16744d004cf,0x32ad2ab2c4d23c4688,0xaa784d4022699ee65f,0xbce8bba26882678a89,0xdd946134813400ca4a,0x32cb1360135c13580d,0x26d0197289b2098c38,0x9b809b205c26b826d8,0]) (by decide+kernel)
def stopd7_30:=stops 40 [0x189087c8008708612b,0x611b603ae51e087580,0x800821675800871b25,0x21f600a6cbb00efa5d,0x21f60033421f200334,0x2a92ed4c401760059c,0xd802c12ec004b87580,0x6a5d80f010f900a665,0x78421f200f7cbb00a,0x7d801cf2ec029b9760,0x62edd000875800d908,0x22043ac029c843ac22,0x760043c21d71021560,0x96c5d9e1192ec01309,0x88c93097728464bb11,0x2ec4677176232efe5d,0xee4bb119345d8c119,0x7a41d60]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 105 1240 [0x374d0985d156d0da52,0x82cdcb4a26f826f011,0x96d7b406022c080846,0x965cb7713800318cfd,0x8409dba595b7695b86,0x15d044de04da1b6613,0x89b609c436acaa84df,0x6cdb3d60b7a0e7cdbf,0x8c2eda82f684dc10f6,0x142718983364d32367,0xcad8b676ceb5a1390d,0x39896587ca2728ecae,0xd13a813a413a0139c1,0xeb04e625d70f944e51,0xaf313a4744e604e804,0x96513a85422760eb2]) (by decide+kernel)
def stopd7_31:=stops 40 [0x3ac60090758090d8eb,0x41d60241309d60241a,0x520eb012081d600ee6,0x80f488f90090e5d809,0x812ec076447ca24c5d,0x44a600bb004a25d807,0xa40ba2741560291f,0xa01481104e8052e87d,0x23e8042a47d00a440f,0x4513a015011e402a0,0x5b93a014811c4e8052,0x40fa01a01104e80680,0x2e09d04480d07d00d0,0x85a0fa01a381f40340,0xf68049d001d5047d00,0x68049d00d009b27400,0x2349d0c01a01274025,0xc11f60010f99f60340,0x1560371f60067]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 185 1261 [0x994328404209d0fca1,0x7536765087ce29756e,0xc53fa9b16bcb91d619,0x4ae3b390d2ddc240b2,0xa49d6c99552f12a5c9,0x93ccbca92527ffb9b6,0xaf2e241954f88f63d1,0x2858c4e391e891af4a,0xdc59f44853a4de552e,0x854403334a65165148,0x29594fe688ca49f3da,0x63ffc12d6cfcef9e26,0x249e7e61f3893ac953,0xa91dae72c0af0bdf2c,0xff9b93cff9d2cd507c,0x7997f975c8c65b4655,0x4aa53d961658ab8de5,0xee7e67329e204489f1,0x5899666c15e68f32d7,0x5df6d6585b6e6]) (by decide+kernel)
def stopd7_32:=stops 40 [0x3ec010dc7d80ddd0fb,0x3d0fb3c0b71f60216e,0x208fb0012240fb0012,0x244fb09104d8fb003b,0x1d93ec03c2976f0600,0x22d8bb003b25d80091,0xc0048943ee50489761,0xc39c0023e400489c3e,0x55800933cc00cc823e,0x841267d80201267d8,0x2f3047d85580e07d8,0xc0023ec2ad60004998,0xc7411f603f023e466,0x237a1e61be0011f60,0x1d381f611203a1f60,0x8d207d8008705d133,0x682289980341047d80,0x8274002e41104e8004,0xfb1570440fb0017a08,0x3e047dbe0440]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 187 960 [0x7c28f05af9900c5ae5,0x771344841851e3c917,0xf61480f5c0c28f9afd,0x9081e59073097a1c6a,0xb0a40670c291025e82,0x7b0a3e6bf3bc269106,0x88c3cd9b30a4678e35,0xe1852505243366147c,0xa51324148c201a1d6c,0xe565f5dffd0a4c4bf7,0xfb42e58ddd2ad8bfd5,0xa0c49a5e728a4e2ab7,0x614a8945293df29914,0x2b2511d482dbd2860c,0x84f520a6f2a27a02c5,0x452c16e1e61eea6fcf,0x9ee079a0798410c319,0x33d540ec2970a8a5a0,0xa5206514b4149c5441,0x32ab28a5e6dfd0330,0x9612882879a815852e,0xb9798a600a544a2fc2,0x3205ca29892c58307c,0x1db58a681ffcc53305,0xc14d4c1db59ffee61c,0xb183b0a64408c0f143,0x406c29b8288027f029,0x7046a026147c088a22,30]) (by decide+kernel)
def stopd7_33:=stops 40 [0x3ac02e04411b7c08bb,0x2b00781104ac224010,0x47d8f7822ec00220d9,0x11e603b023e40760,0xb81d64da0011e653a,0x8694fb0008694fb01,0x21e11f600694bb01,0x5d808468eb180211d6,0xc4bb0008cc4fb4dd00,0x899f60011329f600c,0x71330010e08a266001,0x6d80189047c8008704,0x4fb005ea5d8004196,0xe811f600404bb00084,0xb203005d80f408f901,0x1f6002dcbb00082dcf,0x53ed600047133000b2,0x7c25d801f52ec0021f,0x846cf900]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 176 1274 [0x4e01448143813fc2d7,0x802e814c014a0147c1,0x66c1a836ce9b556035,0x75b908c72303529950,0x3c29b029a8114ccd,0xa053905373d9cb03c5,0x51e05141ad0a760453,0x90028a81f792b6ce18,0x760a5e4b1458f66ec2,0xb9a9b0535106d9b30a,0x414e8f0b57346e4228,0xce79496b336795e146,0x2ecee14f0934d736a4,0x514f4060ff4b7716ce,0x60c1e29f8aca2c53e2,0xb1629f128b150097e1,0x7e14b09458a7a0a824,0xad6cc9b5161468e651,0x8205b316f3882638d9,0x84660c290828d8102e,0x7b6a0c1701160a700a,0x614900900c713358d9,0x525052200c5051c34f,0x458556adb9150cd72c,0xaa6162958aca0fcb79,0xab52c2c18a562dd595,0x32e617e55a8616]) (by decide+kernel)
def stopd7_34:=stops 40 [0x760011a19f600f8cbb,0x52ec0137823e401a19,0x1e25d80041e27d8034,0x167047d80b408f900,0x78001144cf100047d8,0xd800d9047d800570fb,0xf803ec1262edd00047,0x183ed80ff803ec60f,0x3bb2ec7fc01a3ec7fc,0xe601e1cbb006265d80,0xd6c001329d600994e1,0xc01598899f600994c1,0xb002266627d802b32e,0x1de8899f60044cc4cf,0x801132879803bd2ec0,0x80113346db0002266d,0xe20010e7980087b479,0xba0010e7980087fc79,0x10e48fb0874c5d]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 158 1348 [0x6696e68bdcab28b965,0x9c53e2c52d2a67c5b7,0x828bd2d22bab3e0c52,0xb67c1b75696bb36ecc,0x609aeef7b0b7785f92,0xc0f5ea857565e9b736,0xe9fdfd4d254cf736e4,0x92967b5b716e69b5c6,0x5ba5d960f549d2732d,0x1bcaacb07ebd526495,0xa5b9d2c9d20c999771,0x10a955214aca51d7b8,0xe05782c8d4aa83c88d,0xdd2fdf2d793896e5fb,0xd28cb717aa97af2893,0xe94d2b695b2c9d4b56,0xe3bfa7fdd7ca2b75fe,0x471ef65e442e46db5f,0x11a60f]) (by decide+kernel)
def stopd7_35:=stops 40 [0x76012f4bb0010e48f9,0x92ec0043a83ee20439,0xf165d80087ec7d8078,0x624fb1800624fb00,0x31268fb0031260fb60,0xcc03c797601e34bb00,0xec05c0833cc0640833,0x67c80241067d841a62,0x20cfb881065d802410,0xd1cbb0079e44db00a0,0xf25a9f600f3c99b678,0xd8048d2ecf0b397600,0x3ad64a3c75800cb386,0x47dac0078e24600f64,0x1efc7d807952ec01eb,0xadd003c75803212ec0,0x1f603d0539f400f763,0x13ec017b97691e03d,0x7a1]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 132 1367 [0x968db7465e3f1e90cb,0x7d2331f948d307e38f,0xd90b8b63af67db127c,0xbfa54ca4b6e84a5e72,0xb9c77f74ae95d2ca11,0xacedb946509c2dc3b6,0xb05238f4e3c8270370,0xe199997c71279c4dc3,0x972d8e6d6ffca70b3d,0xaa23410dc2b13b8562,0x5c0adaeef0334b03b4,0xc5c130459f0236b96,0x515898f6811b826732,0x324286aee8f63db826,0xad5399b8160cb0cbc1,0x128f02c5]) (by decide+kernel)
def stopd7_36:=stops 40 [0xc07580f470fbf580bb,0x71b246032363ad636,0x6692d8bb4a7005dac0,0xb17603f363ec010a97,0x53cb9d6e80363ac365,0x91dc7d8095a3727402,0x46925d80dc79a7dca0,0x1292ccfb0129e64eb9,0x3ac019197728364bb0,0xb47d803ad2ec008594,0x4afc7d8079b2ec04a,0x8800cd3ec0066e83e8,0x334a6cfb00f3a5da4,0xd2a4017600334a1f60,0x80fb007425d9a3e02e,0x12e00fb167c05d80b5,0x70d1cf30970060fb18,0x3205b9f600954bb00,0]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 146 483 [0x410880d801598079c2,0x15a808ad20ad06b120,0xae108c0d8407a015ac,0x1826bbca1b19286c44,0x56d0569250d909456c,0x7410900d9460981e90,0xbc06cc6b15a415a013,0x26f8c1303d60ad409,0x3d830ec2b582b602b7,0x2826f02b781b38c130,0xe5765fe765f2841e21,0x7e6b965ca1e201df9a,0xce78788316c0f71287,0x5711ce0da015c007b,0x6d46b94427036901f0,0xb59adc2b912c571258,0x305733c27017797ca1,0x1f4057435f99fe941f,0xb007d4962ba9ac5730,0x6dc4b9436d2510a40d,0xb81eb01b79ae58aea0,0x804e2bb81eb02bb00f,0x3c37135ea8af04a1b,0x982d574a1b90acac13,27]) (by decide+kernel)
def stopd7_37:=stops 40 [0xb601e7cbb0190eb4fb,0xb27980c860db180321,0x600507dac4c5dac001,0xfb0168c1f63005a3ed,0x3ec84401764220059c,0xcf30064a5d80167325,0xd49764ae00bb780059,0xc400c1b63310036c01,0xfb2898bb0050d24f3,0x1e84bb002d25d80505,0xd80b868eb1802e1d60,0xf07c0053bf07c3c4c5,0x827c80f0a3e7c8053d,0xf1a3ec600fc7d80f05,0x9802ec84c006c9f603,0x4c84fb001b26567d90,0xf2ec006c94f9f60036,0xf005d847ba007d8029,8]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 124 884 [0x15b0bb96be522794a5,0xa5cca3eb7ae2bc049f,0x9658dcbca8af40af24,0xc15d81584972ddd806,0xf15dc97ef8a8c0315e,0x2bbafed2c546057c3d,0xd817f615f815f41554,0x6d715e4dfe529652c3,0x300ca8af47842a0980,0x9489e566594aa88581,0xfc94b9c3d45624f94b,0xc1ed01ec92b08c4115,0x2ddc183c3d925bbb06,0xc2c002b712e48c1ec9,0x2c21684c0b07b6304,0xaac085c07ba0b0213,0x60ade0ac807b80b04,0xa8b]) (by decide+kernel)
def stopd7_38:=stops 40 [0xd600a84bb7400a84fb,0x4c5dba0068eb18e801,0x7644a98bb18f465d9c,0xc8262ec3fc817631f1,0x176003bcbb0ff0ad2e,0xef4c5d856a62ec4dd3,0x2eca5531765f298bb0,0x4a5d8c1d1007d97ea6,0x124cbb18003f4fb18f,0x50491f40049491f43,0xc029f9760090869f60,0x120d13ec0121173e,0x400a0923e00092923e,0x4029f923e401210d3e,0x49c40123e40121173e,0xc0102923e40120d13e,0xccbb8821a5dc47a72e,0x2217d97710e]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 217 904 [0x88c9d98260f7016102,0x6058585042f0981613,0x858535c57f37f10c02,0xda6b8b0c7310c42605,0x7f757f61618d6c0309,0x8beb0b100b0e6b5f9b,0x2c48bdb2f8c21901c6,0x25c8241021a1ae1c70,0x4071e27c588197600c,0xb0a6b8b166ff2eb8b1,0x2f2dae21a81c80bd30,0x86e07226fe2c60bc3,0x344faeedae374f8908,0xe0dfc3921766121416,0x1c989f163c1638d710,0x4a1ca04e22d9ae2c80,0x8b0587039539938b14,0x164816440cbef5d185,0xc10f781218111c164c,0x5889007be0b2873cbd,0x28550a3d7160f780fa,0x19916449617222d2dd,0xc165808b2a7bd1065c,0x166896116641660165,0x2af8f658b3643fdf2f,0x323ddbcb0fbc59925e,0x1ef972f6e8f087300b,0xac007320459519e2ce,0xb02cf1ef962ce9ef08,0xf04558039a022cd02c,0xdb851f2c59f2df7bef,0x61478b40075e075a4b,0x3e589c607362dedb79,0x153c1390112408b426,0x2205b9822d118f1550,1]) (by decide+kernel)
def stopd7_39:=stops 40 [0xa07f4fa00a07dcfa,0xf601410c9f601ea4bb,0xf60141a59f633a0141,0xcfa01d9504fa00a081,0xa697a01eacbb01d950,0xfd5147f273245e9139,0xf94a16eb0f94b77ad1,0xc1ee316323dd9642dc,0x8c6450f7c4c8b758c8,0x323dd95c2dd914307b,0x774c8b778c8d1ee31e,0x23f991c347b8c6470f,0xd91ef986323ec3cc63,0xcf8fe3190569ee304d,0xdc8176f5e3fb2245e9,0x87b82087c87bae2ec3,0x7b843075b00f70875]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 139 1443 [0x1b1c2d1f7098bdcf2f,0xf9491c6480c47b9b2e,0xf0ede719b88697bbd2,0xf876097a58ff99fe08,0xf3b822cdaa1479043c,0x64e26c29b8d5e7f1b0,0xc2389b39ee313b1714,0x762e26c31725d8934d,0xc9c45853712608bddc,0x4dc2388b3862762e24,0x5c762e22c31725d883,0xb58bc961ece8b88304,0x64ec0af05c359d2c41,0x128e1ad1148b8a62b1,0x677042af86333866e3,0x9da3f616c77]) (by decide+kernel)
def stopd7_40:=stops 40 [0x761ef08bb0f70440fb,0x7505d87b922e43dc91,0xdc8a4117a1efd8bb0f,0x1fc8a42c4b72297b12,0x57b02292bdecc7f4e5,0x3c14939ded47f22930,0xaf7b71fd20a49c39d2,0x1492bc524915a29248,0x4e08bd2270b3046ea8,0x44e1a65b913bdc96e4,0x16669e67aa39a795e,0x18599a33cb0d524af6,0xb1fd216195ef763f96,0xf047f7bf1fdef47f3a,0x785982086eae0b327d,0xbce581666bb00b3086,0x2c0b3046bce0b3286]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 74 1460 [0x28e3eaeafb70bbc13b,0xe08842ae54f9cb46af,0xbf7bdeff859c8df3a7,0x23e7fcaa317ec66d18,0xfe7ef2308a318f8919,0xc32fef00ea00ea3de5,0x1aa95428f9549f4c34,3]) (by decide+kernel)
def stopd7_41:=stops 40 [0x3a166489f0b30450d7,0x54a5bf60b327c2cc91,0xd4b0d396e18874b70c,0x96e1aa1811ea583123,0x8b0c7b861972dc3125,0x21c7a84586347b8c0,0x21dc1350c0880e4d66,0x1c6935181810e4d430,0x72661e63030e4d8302,0x438f51a71c5be61818,0x473ab2fd4061c7a862,0x385bbc1472ddf0c7f1,0x481ae1ce28e60af147,0x8b748e831ce18a9cb7,0xb13d2dd216295e49a1,0x9b0952dc26c4fcb709,0xcb72971fc26ca5cbf0,0x26ca16eb026]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 116 713 [0x6fdf4fc8cee4f57f63,0x2cd024a92bf43e94d9,0x5a605a40b74059c04,0x585b43cac285b205aa,0x6d8ce2dd9e16e87f18,0x16f40b7409d8a2de01,0x876285c405bc0b7673,0x62f21780e8a2df0171,0x570bd0b7fd2dd0bc0d,0x5f03cade8f85ea5bfe,0xa539098217d94fd2f8,0xf817f02e002df8a85f,0x3010d0c0016fc57c17,0x3430305b5030205c00,0x10308050c183430505,0xf586120b86045c205c,0x6861a0b4f9845c20e,0x187]) (by decide+kernel)
def stopd7_42:=stops 40 [0xb2bc26ce16ef026cb7,0x70c10f509b3057b009,0x1fa2b63fda0c10f509,0x5b86041024d3598082,0x39e5b860970e70c552,0xf1a70857ba0c10e70c,0x942dd612796e58a10a,0xe4a618b70c4a25b927,0x6102fe6742de604996,0xa1eeb26023de6702fe,0xf30bfcbf9950b79808,0x6142dd64c2de625297,0x64c2fe61c2dde4c2de,0x3dc39c3023d661a2fc,0x3d43100933dc664302,0x81ee1be1811eff8302,0xdd3]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 138 783 [0xc2f10485c505c4085,0x18c1cc31703160517,0x86380ba29bc2e382e3,0x45c40d0c805431d3dc,0x192010c8c0c880c841,0xa05b80d0ca4543283c,0x517203432b05b9032,0xa1970ce2e486f832d,0x300de6f432f0277453,0x60b0cc41728345bb03,0x6819a0286640b980b9,0xb613b0cd4145ce3c2e,0x86740be0cd837c2e71,0x45d205d105d005cf05,0xf7969833b24a6174c3,0x2ea868ba87df06780a,0xac9d8a19f1b619e8ce,0x6aee17200d0cf067e1,0xf83450ec517580d101,0xc2eb868b927d0d18fb,0x4c2eb82ec06868e43c,0x69044]) (by decide+kernel)
def stopd7_43:=stops 40 [0x51fc7b4117e2b608bf,0x182dcb70c082dcf77c,0x70c083c4f70c0b21ee,0x8f7b41811ea183c4b,0x83023dc302b87be20c,0x2e18c1ee3025c31eee,0xc3640b73dc954316e1,0x4b70d90c1ae3036435,0xb418f758a031eeb0b1,0xb92b862ded06307b8c,0xa16f8831835c6620c6,0x5a4316ea03143dcb14,0xf70d70d1ce3035c39c,0x63dff06347b8cfc18,0x3a0c73847862dc23dd,0xa7b3e38fee831a39c6,0xad3cd2ac7f0f30c15,0x3306]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 136 1494 [0xfc2ec0ae6aa9d1ade2,0x50cc2f226f8cd516d4,0x85b44da158516a8bb2,0xd6fabd06c06c171a11,0x7c071a05bee91a8d04,0x868c67f616e28d00c0,0x619d8b33313cfcc07c,0x45da2646561ccadaf3,0xaf166165b44f31b0b3,0xad2f30bb647e606595,0x72db4b8c68bb85a2cb,0xdc2596554af2d32ba9,0x5756576177403a0345,0x962caaca689d995985,0xb928b5a2ca4d2a328a,0xbbe012e4a0c2ef004,0xc9e80dd0d8727b00be,0xc6ff393193501a449a,0x4964b404984e2f010d,0x2501ce1d8bc273929a,0x9259]) (by decide+kernel)
def stopd7_44:=stops 40 [0x181fa18f7183a218f7,0xc7f1a77cb2edf247f,0xf524a8a5e921922f49,0x7f0c48344f50c4845c,0xd1fdf3c7f1c91fdf34,0x63f903922f5f447f4a,0xe9216d2f5410397afa,0x27d72f5f547f502da5,0x17a3c648bd7d9245e9,0x41267aac54b2dc78d4,0x208f5581c208f50e10,0xe42dc25c384b5781c,0xc386e16e1ce1c25a87,0xbee8fe1c248bd7db1f,0x91722be48bb501c25e,0xfbe3f8afa82ec57c]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 71 916 [0x82f0042d98770c5227,0xce10e3d5c1fe0da2f0,0xbf8213b933ab842ae4,0x734055c3992dff2ba,0x176c8f873833e6acef,0xe6ac10e740cb571774,0x68bc40be545e231aaa,0x54def042a9a2aa2f10,14]) (by decide+kernel)
def stopd7_45:=stops 40 [0xfc63fa454d2bdf847f,0x5243a01ea7ce0871ea,0x7201cefca3fa81d00f,0xf45a6016f002dcb749,0xf00f524fd25ebf3922,0x1922f42d450cad2422,0xe30440fd143505e8a,0xfd63f871922f52bc7f,0xe08bd7ed1fd407197a,0x8df259045ebf78fea9,0x205f8e982087eaeac0,0xc93f897a96248bd1d3,0x1762dfe0b916f0d32c,0xbe09d18d0d325c5bd4,0x84c823b540c693e31,0x5fcc7f0c1099387386,0x1f4822f]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 56 1506 [0x5485155171c7c32fc1,0x1182ec7cd570cb0845,0xec720b2babb3c84ce9,0xb68f1826e3e68fda3f,0x9c6ae18dd95e396763,0xb8dee2f374918b17]) (by decide+kernel)
def stopd7_46:=stops 40 [0xf145bbfa8fe7d270b7,0x324b77f91fdfdc7f3b,0x551045e9a8c62dc534,0x2e25be82c72f9fec7f,0x42e27e0b886996effa,0x1ffc0b897aaa63fe80,0xe413a94e19320a77ff,0x9f596e7d63f8a7c82b,0x63bc008ee7d63b864,0xaab8feaaa3fc028ef0,0xf864aab96eaaa1925b,0x9f05b8648c796aab23,0xdc327f16e193e0b50c,0x2d4d4556cb78070c92,0xd2d4325574b70c9809,0x325564b70c955]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 56 1507 [0xaa28bcc54a37b8a8c5,0x8a8f9f9179bdd9bdd1,0xc05e154604508e6fff,0x3e7f180bc2a2defcf8,0xcf9a2cd1519dd3545e,0xed1d51668aa81140b]) (by decide+kernel)
def stopd7_47:=stops 40 [0x91ffc2a997a29f70af,0x48d4cbe3eda408fc4e,0xad209f05c904869967,0x165b87486996e1d320,0xf55f1fc3a7c17a1d30,0xb01e3f874a82f60347,0x88b4b78111fd411597,0x54be8131fff11696f6,0x57285b9ab822f43acd,0x45ec0a8fe6ae70b73,0x4d5410e3f605c7f561,0x17623a16259f855f2f,0x82087c88eae2ec4748,0x788474bb11d845d88e,0x625388ef62edd08e97,0x5d857e6fc0c8fe3761,14]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 17 1508 [0x285eeacb36abdf9c85,0xae127093fe]) (by decide+kernel)
def stopd7_48:=stops 40 [0xeaac650b70e5d850d7,0xf2d4f04516e2827ca1,0xb12dc47c2c4b509d11,0xb12d427427cb509f0,0x64af81d1de06c7709f,0x1f1dd207c9ac9ce90d,0x4b582311f2d6084778,0x9c7f56509f2dc47e09,0x2f55a47f09f11b2f55,0xcb556b09f287ada09f,0x9cbd82709f2d559427,0x46cb709f5692f427d5,0x6e47a3f87cda2dc3e4,0x9661f247a5b87cc149,0x11f828a1625b917858,0x5a3f8a2c1596e28ba0,0x4198ff0623fc178ff0]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 20 1510 [0xb8a29a6bfe28451c52,0x1aaf9555ff151d1a]) (by decide+kernel)
def stopd7_49:=stops 40 [0x2e65bda1732de0d47f,0xf5d0b996ff85ccb7c4,0xe70b7277285b93b822,0xf93b9a2fc613b97e4e,0x47115d5b0a1af06e3,0xfeada08bd8391fc56a,0x88d6cbd56f045ec1d8,0x85bc1ec82bcd6c117a,0xabc5732de0fc7f5713,0x8f5144965b86a8a047,0xcb708b1408d508b140,0xc716e35e0871ea2865,0x502871ea2890e3d49a,0x4f91891195f08208bd,0x28b72317428e73efd8,0x992de114fbc51f7086,0x67bb09f3f10]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 54 1511 [0xe9bb1fa9a3565a3545,0xe0fb1f9cc810e6b478,0x57a3cdc91f91f8577d,0xc7ef23f1bf2bf21187,0xbdc3f4d5e8d1e3e6f7,0]) (by decide+kernel)
def stopd7_50:=stops 40 [0x7ae8504c9ce2a11cb7,0x23b6904c823f612411,0x1ae4f21325704484c8,0xec2de12c516e7e7885,0xe2a134b71b1d85f964,0x3dc85c6a4bfc42b61a,0xd85dc27ec2f885f614,0xc8532ed5d46a4af851,0x7d211195e44657e57e,0x6bb613f0aa3f840ec2,0x2212dc611096f9b617,0xea44268b7221305bb0,0xaa42c28c24a9060c51,0xa8ef8a047a84096147,0xb8c18a046a8c18a047,0x851ea28874b71454a5,0x2c2891ea589acb7bc5,0x165028f5]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 84 1021 [0xf2fe77c2dd2dd1bcaf,0xe809f6c4031d0a3464,0x17c2f488dff1440405,0x4bf3474fde17a47be3,0x687f5f33450bdc3c83,0xd62a137caeb17a8742,0x57686375d3e7e4668b,0x29a28b351ced5f0b47,0xe17a809a171be62f58,1]) (by decide+kernel)
def stopd7_51:=stops 40 [0x481ce28f50811408dd,0x8e71454e5ba41570e7,0x228fb24d145ba4742,0x7785b93389e96e5961,0x87a933982be15c7f26,0x410f5859085b84b8a0,0xb75c2811ba3f23fda1,0x73cb71412e1ce28aa4,0xa7ea28b5742821ce28,0x87ae24428f5442b21e,0x84996ee910a3d510ab,0xc12e28f5586ba5b9ae,0x2dc94c516e28944b79,0x8b70e71408f51af093,0xf208bffc2811ea4ba0,0xea282dcb7bc2811fa3,0x23d4507896e12e2811,0x16850]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 72 1516 [0xa3555cee9cb571f397,0x992a13405d25e9abd1,0x54523432e5cc38fd4f,0x355166fd162abd5e51,0x951668b555c6a96dd5,0x62cb9b2fe37ee7cdf7,0x474cd462f9d54]) (by decide+kernel)
def stopd7_52:=stops 40 [0x4d4552207e8aa5d0f5,0xa1eb0b608bd1548114,0x3d46bc10499ea285d7,0x2d49745023d4664502,0xe87a86f8a047a92e82,0xc823f0574e07a8448a,0xc822f47e45023f4505,0x44d27c88a8a047c8f,0x1416e5a8a0416e7a8a,0xa8a041e27a8a0590f5,0x3d710a047a9f88a047,0x11ea5922811ea2815c,0x408f91b11408fd7428,0xa84babb96aaee3be61,0xeaaf612e28f5579145,0x4604b8a3d425c505b9,0xc56457d3d425c5183d,0x6b8ac816e7a92a8a2d,0x2b21835c60ac8]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 115 1520 [0xe02789919dde361495,0x5461cd8a8f1f9e2602,0xfefefa8ece42f85a3f,0xd80f405a3947ebc0c8,0x80f0062b628b365e77,0x2e4ef34b9a6c59777d,0x9f17cf8b5718a31f0b,0x4d1f3bb4c06c068b37,0x168fc2d1a3bb2c07c1,0xa2fffc59735d8603e4,0xf465f8a4fcfaa2c95f,0xa2fd345d3d79a8d5fa,0xd7a3149c5ab4c5a]) (by decide+kernel)
def stopd7_53:=stops 40 [0x8f75843e5bde5828f7,0xb8a2dd628147aac502,0xf8851835c662146b92,0xf3bc28a1ee36228a1e,0x85b90f8a287be61450,0xa287aa81450f721f2,0xe1ce2d228b757f1dd4,0xc9147b8ab868e7182a,0x8f145b9648a347b8c2,0xa11e28b508f7428f50,0xe718e851cee852c09e,0x8798d88a387bba1468,0x415a7b8c4ed2ff30a3,0x2b4f7cc36228fb0f31,0x628f7cd7851f636228,0x2b4f3bc289ecf7bc20,0xe28f7183a228f5cc28,0x1173d49ac45cb7189d,0x512]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 90 1067 [0xabcb8757e38f9bd79b,0x6fb062462a3355c9e5,0x58b4c9d1aa29686c8e,0xb3746c5cab23e7ed16,0x3fb0d1c5f60d979cdc,0x95ff459be7b53479bd,0xdc2d7591a317dc2d45,0xeb385f83a961452717,0xae2fb82da21902fc1c,0x234962fd18bf238d8a,0xef5a2fc88cbf149c43,1]) (by decide+kernel)
def stopd7_54:=stops 40 [0x19d5028f51448344f5,0x6e90874af5028d2cf5,0xf45a47f0b71fd5fc11,0xd4b0a0923f4b092923,0xaf14d09d2dcb102923,0x1c5b8408a693e90f6c,0x3f78c5b921d18f53dd,0x8b78c16e5ba4b918e7,0x81c63def0fc97e2d31,0xc18227c908bc63d6f0,0x508d047a86ad2047ea,0x7520cb95e90664af0d,0x8458468235c22c1043,0xc6ea49038edcc1165d,0xc6e8bb821c7c840821,0x871f3f020e3e57021,0x29038ed0b50438edf8,0x1f240e3a7e481c7c8]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 78 1530 [0x39f54852a8fc5e209b,0x412964da30408e007e,0xa36147cfc8d520b6cc,0x6aaa2e5c9d53555095,0xb54211364a89511a3,0x1f859bc6a8b168ecf3,0x9bc7cec9b23e66c515,0x4597171a39bcdd9060,1]) (by decide+kernel)
def stopd7_55:=stops 40 [0xfa98e08bd0b59038ed,0x1c7ac2a438fda44071,0x1c7c85c821c7e12e82,0x1c7c821c4d27c88a82,0x2921c7e8c4e72ff302,0x2921c7a938921c7a89,0x35f1c7aa81fd1c7e90,0xe820876a81c7f27aa8,0xc6f6174afcc2564d93,0xbc6f6184af85f1bd2b,0x45ed8a808f58631bd2,0x277e1670ce08bd8650,0x4a709d9053fc0b12cc,0x73fb1fc206415f202c,0x1a4773fb1dc274fecb,0x610233e1b47786b1de,0x70818457c23c32bc20,0x21bc274b]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 67 1138 [0x2a37fc5e7e1c922f85,0x6ae24303000e8a2df0,0x91f1804f2336117e83,0xf9f17c2fd86fc8e244,0x28d19a8e8f9a3343fa,0xaf7c6a891453340420,0xcaf3b3629deb0f8aaa,0x2b4fc8e5f]) (by decide+kernel)
def stopd7_56:=stops 40 [0x658408236c2742dcb7,0xd4277c16e13a31e5a9,0x82cb709dfc5b84ef82,0x4954b709d20b2d4274,0xe0817457840dc2bc27,0xa5d965902ec2042f4b,0xee59840c3897c596b0,0x7f05c8bb8699661ae2,0x8a58de95e37a40af17,0x2bd70de95e37a36a57,0xcaf14b2019e679e184,0x3b612a5bc3a8fc121c,0x816e9923f84a89f96e,0x5c7fa4fae0952dc254,0x4abc21ce99612a10e7,0x5087a84a922843dc25,0x2087a84a82087ba209,0x43073b0095087384a8,0x4a8]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 84 1538 [0xde73459a2ebc74c5e3,0x448b7af9a3169aa2c,0x18001dca7ae9e1fd6,0xcc3fadd5410816f5f3,0x608a32e6146ef351c3,0x5f272eade5d98d5577,0x269613404217365d1a,0x3a4b833a1505716557,0x582115b98d5bd82b83,0x16f6894469a95b]) (by decide+kernel)
def stopd7_57:=stops 40 [0xdbd008227865e10bf,0x3e4fe40bb32f0410fd,0x849f27f5c5d8a59b09,0x821f2b829c11bab8d,0x10c1d6c09fc21d64fe,0x82278c0d84219e4fe,0xda15d2dd33477a414e,0x610b7bcb89ffc2ba5b,0x6e17217a5f2678be20,0x7b0ab85c903e844481,0x97c56a40bb0b911120,0xa40fa1150bd2eaf05e,0x40c816f7a115e56a17,0x10443570227fe102ec,0x27d34c10437452c224,0x90237540fb843f5728,0x20886aea408223ab8,0xd0f25bc3bae2ec2257,5]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 69 1177 [0x7c18200869851a3d21,0xd12bc18200a3182412,0x8e3beb81faf9896404,0x314612d0d625a92f8b,0x60c144bee1460b060a,0x1cc08b35ddddcf9811,0x8ffc61717b437dc306,0x1c5c4c23c11304462e,0x8fe1834130c08c1005,0xd7fc2]) (by decide+kernel)
def stopd7_58:=stops 40 [0x467aea408dff8b8bb,0x14833d7420467844ae,0x80821f24660821bab8,0x20886844a204110df,0x412d3e48ce415a8a1,0x8412d3b42d7e043a7e,0xd40410f725f045f85a,0x92f82087e9b182087c,0x87ad40410fd25f045e,0x43e74041753f2a020,0x43b47541043f4b341,0x85a259967fc2cd3541,0xe1689c616a59ff0e3f,0x920d1d633e483ac2d7,0xefe2e9075fc9040ebf,0xd911f3f011a36fe422,0x5cacf870f3f990bbf9,0xcf850f3c5f0bbf8236,3]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 68 1220 [0xfc8d187e8c1c048dd3,0xc37e962f918518b845,0x1aa689907860e1d131,0x981a26582ddf099405,0x60f04cd3c3068689,0x6abf82af204486c61,0xfeb555134c478e267,0x5c61461e62fadd]) (by decide+kernel)
def stopd7_59:=stops 40 [0xf9d8bb75f0bbf970bb,0x129cb3e414f784b4bf,0xc3c82def229076c82d,0xe9056de9057da9056a,0xeca75879053e69055d,0x85cc82b8ff6415f221,0x46ede4408dd1159055,0x7d27c22511033fb220,0x88127e1fc6fc9f1bf8,0xfa9c2de20c6fc9f1bf,0xeb1fe2147f78b125b9,0xb86b88d96e20688b54,0x92dc35d62cb70d7b45,0x8df93e37e409f0d716,0xf086fc9f1bfe04f844,0xf844900dd33c127893,0x510e4]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 49 1519 [0xa60ffe29a29b2e2b85,0x8aea3e68c28f4c34cd,0x5551c95356fc8d19ac,0x23f1ac8aefb98beb75,0x468c611398c22]) (by decide+kernel)
def stopd7_60:=stops 40 [0x2bcd8e11766c640bb,0xfcf147e3c5045f2c6f,0x66e917e15750b78891,0xbfa80ba1effa9023f4,0x98c117f53a16e1bf48,0xf482f481fd501103dc,0xa440df2631fc98c817,0xa85fd4205bd4205fae,0x3dea02287bc2a85bc2,0x11af5065411ef5011c,0x11af5058411ee9af50,0x4822fe907897f50584,0xdac7f42ded52047e98,0xd85ce8207f16682207,0xbf2cd205d88ae8207,0x8047e844ac895e3aa4,0x166c22efb6]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 137 1554 [0x2acfd8f9e9e3c72ff3,0x123ec2e30e367cf9e9,0x422e2479808a0228fb,0x6406a5a47247591e63,0xc5d551c6f1b4758220,0x4be1865b72f851a6f3,0x60a32d2c08911a6dbf,0xa5f270c51663b14916,0x4519de47455916618f,0xa3344d455895fccee2,0x76c485a28c536bcae8,0x931daa89b444d55146,0x748830aae88b644228,0xb03c2e859f19450f65,0x384e686b03e5fd686,0x90564258ec57a1f32e,0xf3]) (by decide+kernel)
def stopd7_61:=stops 40 [0x439c23411eb08754bf,0xf1d1045e8738458237,0x932dcac4116e333c0a,0x4bb4d91fcac4772b10,0x6caf0ab5932dc2ac9a,0x2ac9b4b72031fc2246,0xd2dc2ac2dcb74db1fc,0x11a5bfe08d047afe08,0xb108d2dc37f815e1be,0x2fc9b7a16e4d3d0bb2,0x5b96e11268257de08d,0x3411ea11a1e25b8468,0xe208d2ded04696f682,0xe17217a08fe7411a5b,0xc2220881eeb82e411b,0x2242e481dcb82e411b,0x1104d855c2e41104e8,0x3f0ad41103ec2e4444,0x2f05e82]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 110 1304 [0x9d2c1ab2ee172fe247,0xf7149c165f9f551cbf,0x1ec7e179ff0a526337,0xac166e5cd8a542a03e,0x970f7e7c52d3c8d514,0x8be60b8ced5a62eb82,0x79f14c4962d5978dca,0xabacffe74f1ebe5a35,0xe829a9ce29986ef560,0xd8a68431874755fa30,0x187ce71878bd5b184,0xb4c461e053235a3188,0x8848630f8eaa3109ad,0x2f99ffee6102e81]) (by decide+kernel)
def stopd7_62:=stops 40 [0x82f411bc22a17a08fa,0x41104e82242f481dcb,0x811bb7a1023b4ad42f,0x608b71030440f5bcb,0xc45570236c40c116a2,0x44ae206784488a903a,0x8de2fa40af17d04578,0x5f6115e4da16e5b8be,0x6e4064165ec45c22ec,0x1047a9019c2dc80de1,0x38a08f57868a5bac28,0x82cbd88f1fe2347f78,0xcb909f36736527c25c,0x97b1223f90589197a6,0xd909b893c85d90585b,0x2547fb4a0bdcd68bbc,0x4bbc512e5da81c52f6,0x18a26]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 77 1570 [0xfee6102e8d7e2470eb,0xb3518457d1be2c919f,0xe0a34647737fedce28,0x7ceb6a7844a3e48f3f,0x7f0b569e32a79d4dee,0x4d842ceacb55fff2af,0x155462fde16aaa2c53,0xf78de393455b79ff]) (by decide+kernel)
def stopd7_63:=stops 40 [0xb1690b12dc5a4d7cb7,0x9ae1577ae15f13770b,0x25cc4ff82e6277c173,0xeea28cbbcdf8bbf114,0x7611e13a5b84798597,0x78a71faf3a2bdd4529,0xa5b87987e97e40240b,0x3dc64549009ee40215,0xcba595205d8c2018ab,0xcd6647d5991fd65cb4,0xffcbecc4f659e61032,0x64f65b88185696f78,0x5d6659b2ef305e9742,0xc568ef983f4bbcc7fe,0xe97cb3e48bf59d245d,0x4917e24a1a25f89295,0x9c922dc4e]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 81 1574 [0xb1b2145753165ab4d5,0xf9f57f3946d1f61452,0xca06371eb991bee478,0xb0cec52765d0893903,0xfd3277731799bec9d8,0xca168f5aeef773b366,0xce209b73df7879fdf4,0x575d44c3045c109130,0xae44bb0442e]) (by decide+kernel)
def stopd7_64:=stops 38 [0x5d8a095d97c49684b7,0x88b96e53248bf33324,0x674917240a1a25b938,0x1252457a7e2cf922f5,0x490689fa24a4845cfd,0x5139245a89c922f449,0xbb3f22bc917a49684b,0xb9141241a27e8a0922,0x1173d4a64917a66648,0x4f52712422e7a90292,0x12fe2c5417640a4834,0xcd4176b463ee5f284e,0xf16aa0b71fd5a52fa2,0xfa5fa82472dd412397,0x7f25b8ce9af96e33a3,0xa80bd2f9405c97c696,0x196f16fd8bb115505d,0x3b27]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 91 1577 [0x581b255832d6505c41,0x4dab879fde3160108c,0x62e062d0203b16fcbe,0xdc62f09360cb572518,0xc5e055c92618bc5709,0xc600c5c0c5a04248b0,0xff6f84630032c8f608,0x8136118c437e239a5a,0x6206323de219a3e318,0x333d1f21586323d8c0,0x38633063323fe21186,0xf78634318c687bc41b,0x4816]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ stopd7_3)) ++ ((stopd7_4 ++ stopd7_5) ++ (stopd7_6 ++ stopd7_7))) ++ (((stopd7_8 ++ stopd7_9) ++ (stopd7_10 ++ stopd7_11)) ++ ((stopd7_12 ++ stopd7_13) ++ (stopd7_14 ++ stopd7_15)))) ++ ((((stopd7_16 ++ stopd7_17) ++ (stopd7_18 ++ stopd7_19)) ++ ((stopd7_20 ++ stopd7_21) ++ (stopd7_22 ++ stopd7_23))) ++ (((stopd7_24 ++ stopd7_25) ++ (stopd7_26 ++ stopd7_27)) ++ ((stopd7_28 ++ stopd7_29) ++ (stopd7_30 ++ stopd7_31))))) ++ (((((stopd7_32 ++ stopd7_33) ++ (stopd7_34 ++ stopd7_35)) ++ ((stopd7_36 ++ stopd7_37) ++ (stopd7_38 ++ stopd7_39))) ++ (((stopd7_40 ++ stopd7_41) ++ (stopd7_42 ++ stopd7_43)) ++ ((stopd7_44 ++ stopd7_45) ++ (stopd7_46 ++ stopd7_47)))) ++ ((((stopd7_48 ++ stopd7_49) ++ (stopd7_50 ++ stopd7_51)) ++ ((stopd7_52 ++ stopd7_53) ++ (stopd7_54 ++ stopd7_55))) ++ (((stopd7_56 ++ stopd7_57) ++ (stopd7_58 ++ stopd7_59)) ++ ((stopd7_60 ++ stopd7_61) ++ (stopd7_62 ++ (stopd7_63 ++ stopd7_64)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 stopl7_3)) (LevelN_append (LevelN_append stopl7_4 stopl7_5) (LevelN_append stopl7_6 stopl7_7))) (LevelN_append (LevelN_append (LevelN_append stopl7_8 stopl7_9) (LevelN_append stopl7_10 stopl7_11)) (LevelN_append (LevelN_append stopl7_12 stopl7_13) (LevelN_append stopl7_14 stopl7_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_16 stopl7_17) (LevelN_append stopl7_18 stopl7_19)) (LevelN_append (LevelN_append stopl7_20 stopl7_21) (LevelN_append stopl7_22 stopl7_23))) (LevelN_append (LevelN_append (LevelN_append stopl7_24 stopl7_25) (LevelN_append stopl7_26 stopl7_27)) (LevelN_append (LevelN_append stopl7_28 stopl7_29) (LevelN_append stopl7_30 stopl7_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_32 stopl7_33) (LevelN_append stopl7_34 stopl7_35)) (LevelN_append (LevelN_append stopl7_36 stopl7_37) (LevelN_append stopl7_38 stopl7_39))) (LevelN_append (LevelN_append (LevelN_append stopl7_40 stopl7_41) (LevelN_append stopl7_42 stopl7_43)) (LevelN_append (LevelN_append stopl7_44 stopl7_45) (LevelN_append stopl7_46 stopl7_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_48 stopl7_49) (LevelN_append stopl7_50 stopl7_51)) (LevelN_append (LevelN_append stopl7_52 stopl7_53) (LevelN_append stopl7_54 stopl7_55))) (LevelN_append (LevelN_append (LevelN_append stopl7_56 stopl7_57) (LevelN_append stopl7_58 stopl7_59)) (LevelN_append (LevelN_append stopl7_60 stopl7_61) (LevelN_append stopl7_62 (LevelN_append stopl7_63 stopl7_64)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2598=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 280 280 2598 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2598) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x42ed20519765828cbb,0x14608bb9c1465d8518,0xbb0a3285d850851976,0x465d8519c2ec2fc28c,0xc28cc176c028cbb181,0x45d8ff1723f8519a2e,0xb4085fa4685f80685d,0xb4045fce685fa2685e,0xb0685f8c685fb4045e,0xe66a3fb4345fb4305f,0x6608bf443665ec5e8f,0xf0a11b32bc6cc117a3,0x982bd80d995e36650a,0x2fc314bf0c5045f8d9,0xc314cd4bf0c58c12fe,0x4f70c52f]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 244 280 [0x920a5937ed1e4e4a45,0x89326fdcbc9c967ecb,0x5d37641ac45fdf25e6,0xbef5a89390ae6e29ba,0xafda7978cbf8b3eacb,0x82e2a8ebc9579c965d,0xa53297a73de6ee964a,0xf24f44ecd5724a5294,0x5c95324bf91b37b7d7,0x46afe4bf90b2942925,0x778cdd7f355c8e862b,0x42d7f68dc4b57d8b25,0x9c97f2375b64949d6c,0xec495173148bd17f4c,0xa669972ff2d5d7f238,0x4ebd7f64ed2bf90a08,0x35ed79cad7c1b3c327,0x37d27b7ca5abab93a3,0xabfc449504e54ba68b,0x3f4f3ee51fe57c5f6e,0x99f997e367d7cb917f,0x9b9ef377338d3fe71b,0x3ded317abf8fec5ece,0x3fe7ccc5f18e321790,0xe56c6cfed]) (by decide+kernel)
def stopd8_1:=stops 40 [0xf2b70c52fc3153e4bf,0x818a5f960c52fcadc7,0xf85086297e18a10bf4,0xc2fc2fc3149f0c5285,0x30314bf0c5384f8629,0x44f8629a2fd806293e,0xdc84043f09247e0c53,0x7f30e420fe19c841f,0x2101f5c841a3fb9083,0x9200107d160020fa00,0xfa008841f0004043e,0x4023e0008047d4e002,0x7841f40040419f400,0xe804a107d0010d8fa0,0x1f41420041f4004603,0x70fa0bf0020fa0020a,0x83e8600107d0010,12]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 454 350 [0x8e3f1cec42f74b953,0x238d18a5afab2d7d3f,0xfd34fc8eb627534fc8,0x1fdedf249f9acfdf29,0xca997938c99e49a336,0x2ec73774dd924ff1cd,0xe9b9e6ce7bcddc79b7,0xd9fc79b4bc5ece5dee,0x78c32f17f5f3cdba38,0x317d32665fcac4f364,0xd2f2fa67a32be9fede,0xd65bd974a995fc89e8,0x34a335ef9a66bda52e,0x48a24910a3707f558f,0xbaac5c4128ac51f857,0xa79949294eb2f24794,0xa65268923ebd07e494,0x5d33448f4cbc92cb9e,0x7968ea6e532f4b2a90,0xa2f9929649299491ef,0xe550f4b32f24cb9fee,0xd28f4b9927b2e7e52f,0x8f3544caa5e759d14b,0x2d6d36a67f29226e52,0x9fa59f12659799a4f4,0x44b260dca529164cd3,0x5a5715ec494cbd2966,0x4ba4a36aa7b2531124,0x594d29ad43a969555a,0x947ea52f4b28fd89ca,0xa52f975e528f541892,0x26a7ada9f5140ca9b6,0x4a4ba5136ab03124bd,0x2665e6e9553aa8552e,0x5eadb265faf4491ff1,0x154caf36a48f76bca6,0x383f2b8cbe453d9745,0x7629794a52f2d491d1,0x37196599a727a5fd99,0x9d293d2e65e4e87a5a,0xe9876681891e52923c,0x17a65e4e8d54a869cb,0x924fcabcd732ed9546,0x9a614caa2554ab7592,0xc448d13286945253aa,0x3123cc16878be8f97,0xf65a7997e0a97e6824,0x23c9976a96f4]) (by decide+kernel)
def stopd8_2:=stops 40 [0x1fc008347d001060fa,0xb08047ea42c20fd107,0xff605841fe30b083fc,0x91fcb08347f961060,0xef101625ba41008fd1,0x210bf081105fa41060,0x2fc404207f99c8fe67,0x7082fc4041b53fc410,0xef182021fe201043f5,0x183bc404307fb01010,0x21068fd188841fa202,0x882fc406996e2c63fa,0x3fc68c7f1a3045f89d,0x420bf100b81fe20110,0xf4402347f8c1008ff8,0x87e85588047e8d1822,0x402e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 389 514 [0xebef45ee2d794cbf5f,0x9ad7900de21d8c9687,0x3d5f4799a7959ab3d7,0x32983f57de8bdc5a92,0x6a9d63a9640b110c1,0xd8ecd9792a47b3a7b5,0x2c524916c772c92921,0xf33d9997a46b7d78f3,0x7665e9deb2748d6268,0x96e91cc5ca3477884f,0xe63e1b9f2c69236452,0x884f86365d37891ec8,0x5e964c4c9bf6473538,0xff132f4d47911edc90,0x166920c31369b94fcf,0xc48f62d991e7eb259,0xcf62473144db6868ff,0x46b16ac5bb1b4df51f,0xc88c6e4d65c11c8ea,0x739fac1f6b76d7118d,0x3e65c1f297f9ea444b,0xa66e3434a98fe607cc,0x709a9e7e3fde914c1f,0x2e5a99bac7fb048b6e,0x7ffb99aca792299dc6,0xf822317a164dfb4fc2,0xd3066f37d5bfda00dc,0xd6e90ac0f0f3f116dc,0xf6d9bad0d1e7fb07de,0x51f3e4846672bd8ba6,0x7b39fcc1f106c0f094,0xdb6e641315cc6e3430,0x6d31a14fd9375bbfa8,0x5f7cf9ec3264dfbfb4,0x6e7eea5e7f332f4dfb,0x79acff935976bea8da,0x75bb6bbcd0b295cc39,0xf8d4f3e7dab9cfe6f0,0x183d9cff6c7f07bd73,0xde6e653fed5ec7371a,0x9fef797795535bfb9b,0x85878d53f0479bbaf9,0xde6166eb133f8b8d17,0x45ac4a6e46bd2e15f4,0x74afaaf32]) (by decide+kernel)
def stopd8_3:=stops 40 [0xe84488047e880440fd,0x11fb084023f4402e07,0x470fd1008a1fa14220,0x2011a3f4608047e880,0x4d47f1dd105f98f8fe,0xc1fe304143ff1082fc,0x2fc4782f53ec7f1050,0xfee8417e2b23f95c88,0xfe3f883868ff1820e1,0xff78417e1e63041fc9,0x5a7fe61820fb182081,0x7a20917e3423f8c101,0xf8c31fc40b596e2091,0xfe3147f5020bd5020b,0x871fbc820e3f7b082,0x13bc8b7e4]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 345 557 [0x28bcc9a9e313a7fb32,0x3d6db3918ffe6f7e24,0xd663558e3648fbdda9,0x9d8ff64d66c6b73d68,0xcd4b07cb1a898a1696,0x359eb4ce71b7bb51c8,0x14dc5a7dca885f88ff,0x67c694dc8de95b6bf3,0xc7f8beb5374ff6d5a6,0x4d97b3e9474b348dcf,0x6a583e359db6a58ff6,0x658d4a9b9a2dce8e86,0x346a6e67339cd4a8d1,0x9a0d4dc76451895c8e,0x2c9c6291a353733da5,0xc6258f5f3716852ded,0x8a34fa97d0a61581f2,0xcba9bb9d069953aa5e,0xfba0c4f7455897f248,0xe5c45332a6ef7db871,0x67d535cd8624ed14eb,0x2c0c2215893cdd9361,0xadd6193b3ae73aa9b0,0x485995ad3274f1617b,0xad6b4288f26872ff3e,0x328cfa0787c1fe6cb9,0xae7d6a79b388de0f97,0xe5bc5c8fe652f21423,0xe2fcdc62919b4dab03,0x7cd667a9fc374bd491,0xfa87df2f0b8a9b48f1,0xd58ee8f4819e0665cc,0xe5ef96dea657bcd563,0xd1e90b03f7a7e1296c,0x647a40d36a5e7b31d,0xc4c9febf2a8df64fcf,0x3c6ce9febfe86f7d7b,0x63d5a5e8fb79d3697a,0xcada7b1f7152699de9,0xf2679152f3d19e96e6,0xcf5648182af92a27b1,0xdccd654d48a479b0d4,0x15468f]) (by decide+kernel)
def stopd8_4:=stops 40 [0x9717fc8817fc82c4b7,0x7b0e410efe40821fbc,0xa65b86bf22df904307,0x11fe31c7fe508bfe41,0xfc6dce16e36e50b750,0xe60bf6036e5f8c1b72,0xc7f8c91fc6dcd17e36,0x7ab391c3df9642fe32,0x39143df1722ff908d9,0xb917fcbc17bcae17ef,0x7916fc8917bc8917ee,0x5ff2505ff216b2dc6e,0x9031cbb2c18e5df2ec,0x45dce0c72ec31c2176,0x3942ec28431cbb0c70,6]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 134 369 [0xaa1369879a365d2ff3,0xd30747e57c48c248e9,0x93c73d093807e7cf61,0x592ff5e6e094009380,0x7d4ec2521e84a2721d,0x42e570c3d784a67995,0xafe1b955424f15fae5,0xc2543de0ba1ce10940,0x1bd773b84a2079c9fb,0x3975460ba817bca344,0x6d95797b095465daa,0xf612c1c84ae530612b,0x96c65da84b404b232,0xb82383095836cabcb3,0xd590612c02d9e7fc84,0x4ba399f]) (by decide+kernel)
def stopd8_5:=stops 40 [0x5d8639c2ec2fc31cbb,0x1cc176c031cbb1818e,0xbf2c10a5b8639a2ec3,0x2a22f4214217e90214,0x7a10a08bf9c10a5f84,0xde33c7f8cd1fc21411,0x214bf085385b842942,0xf842982fd804297e30,0xc215e90a0caf085345,0xd283045f941a22f4a0,0xf1a63fc688fe50608b,0x524f894842fd209497,0xc4a4113e25208bf9c2,0xfc4a4f44bf8d51292f,0x4942fc2844a4bf3d11,0x304a4bf129385f89]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 220 606 [0x2e2d6634f98bc9dcf2,0xcbb524f2f1470ea2fb,0x4c2afb8ae28fdafb92,0xeac9b7cd25718a348b,0x762c92ae4fb311dabb,0xd65723b16fe313f6c4,0x17913b67c92bbc4edf,0x94a530b30b7f99a371,0x903a449cf7077140cc,0xa8b9a64e8c1da2e4ab,0xd648b22917ed12345,0xd62948f0dd5717d5e,0x7b328c575975be9e6,0x1bd27d7eb75307b6bf,0x78ebc1f08b17a3b48e,0xdecb2775be52d5e116,0xfc5849adfb896aa70,0xb3fb6eaee7fcadb347,0x3464c85a65b642baaf,0x2c3dd87e3e5d15d87c,0x475f17c50c5274228e,0xc6e7bb8576314bc42a,0x21e2cbd3]) (by decide+kernel)
def stopd8_6:=stops 40 [0xfe18aa81fc25268bf,0x81a3f9550307f30554,0x960540fd485a81faaa,0x77d00b12dd202a07e,0x84a07f040d02fd2503,0x7eaea05f90a05f86d,0x40c1dec02503bc104a,0xd150347e8c4540fd09,0x40fe13ba05fd00d32d,0x6902a07e42a05fd205,0xfa0a8743f42ac1503f,0xfd0890540fd044281,0x1503f6102a07e82a1c,0x540e1fa0a8143f4284,0xfc150347e8c0540fd0,0xf9518fe3bb40bf5031,0x650287fe2a05]
set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 264 365 [0xa4146e0fea5cf6f1d3,0xe0923f322852205203,0xa36613408c59613384,0xce6e61e8ecc26939bb,0xe12a814981490c8b54,0x4430fddf0524051407,0x537426b3e87fce984d,0xce98bcef6e87fa8526,0x3610c1fce12b00f537,0xa1e68dccbbcfcf5461,0x50e5184da435b84ae3,0xe0258019bc764ef50a,0x9415679e1e14594c26,0x62b04de04b2079fe42,0x702198ac12d08ddf3a,0xa68cd87eb09c4e74c2,0x827339c3c25b02720d,0x25c3dca3179d9bacb,0x17dcecf3f46cc3c274,0x14b82f829611852a3d,0x69b0b66f4298059a6c,0xfedb33613a8c9dc546,0x5046ab30fe76613b07,0xf4614c9c84ee78ff0a,0x29a193a1999b655670,0x852e04f01d0c14982c,0x33991853604f2791d1,0x6a9a6c6fc14e0f4d36,0x14e82c295027a36d9a,0x304f632774669b33a6,0x3e8ad387b3a613e06e,0xa14e0eba1fba14d81,0x84fc04ba053e2b853c,0xfc964e14f08f323769,0x4dc509]) (by decide+kernel)
def stopd8_7:=stops 40 [0x2817b1ae3fd02860ff,0x40bf5051fcae6817fe,0x503eef502fe3647f75,0x5e92a05fc6d8ff986,0x2fe3747fa02d65b92a,0xbf8df1fd4502f5450,0xc54c216e9054cb7ed4,0x4cb7153045bce1532d,0x8a9982dd80a996e305,0xabc7f00e0ba153345b,0x48e0bf2ce0b71611fc,0x7008bf9ce0bf7010bf,0xdc16ee0a16e142e0b7,0x82fc6382fdc1c2dc2f,0x183]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 185 672 [0x50dc1cbf431890baf,0x1a4629c5d0aa1e2c3d,0xb75764f62467e9d7bc,0xeccb8dea7ea1cbfcc5,0xfc5d61ee87f4cf543,0xfefd4ed1de05061f0f,0x7e728eefebdf0f215c,0xb0f0fdf507e1e72878,0xac80c8ce5437b50ff0,0xec7cdf8a19ba87c80d,0x9466ebebda0fc229c5,0xb7587e7ef692bc8dd7,0x4a5294bb54eb6a56f5,0x6df34df8a539115c49,0x4656654d254492142a,0x69e9c59062f9254292,0x234e29b910a23440e4,0x7fac47221f864fa90a,0x86e2cb95cee1d7e2c9,0xcea76958]) (by decide+kernel)
def stopd8_8:=stops 40 [0xe0b27068bf7060bf,0x82ddc15796ea0ee0b7,0x748e0b7702c25ba84b,0x77008b79ce0b77010b,0x77060b760e0b718e0b,0xbf50b1fe3847f7068b,0x2d52bcb54117e5aa38,0x7e30208bf2d53057b0,0x8fe3031ca5f8c0c719,0xe30238bf2c3025fc73,0x285fac1812fc604217,0x8604e17ef0604bf181,0x8fa00a871f45802a3e,0x2a3e802a087d2400a,0x2c00a8fa00a811f538,0x5080547d]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 200 710 [0x46bc762cf0f5e4688d,0xeae3b5b1a15becb234,0xaa8dc481ee294a5294,0xcde49c6cc6a2e29b92,0x892797ace45ec82997,0xc979a253a31bc938de,0xf9d7e2b165e8b215f7,0x1d7a3f7abc5927515c,0xdafda7958932e574f4,0x91a273c75eaabc4689,0xdf3a845595baabaaa0,0x9d8b579462ab34ef1f,0x9a8f927b6469a0d4d1,0xb6b253cb9f54a68ae4,0x972c8c9aa3d252974a,0x53df2414b2abdadec4,0xcb6a7525954ae2aea6,0x44499559ab4c4972a4,0xf1254c6a9533cff92f,0x4d3a4ba56557a]) (by decide+kernel)
def stopd8_9:=stops 40 [0xd005450fa00a84bcfa,0x3e82fc02a3e9e00547,0x51f40151c3e802a179,0x2a307d3000a8fa1801,0xf185951fe0151a3e80,0xa3fcb2a307fb02ca8f,0x438fd541071fa5951,0xec150e3fc62a1c7faa,0x45baa1c68ff5438c1f,0x424217ea82c4b709d5,0x517ea8817ea82103fc,0xb05410ef540821fab9,0x65b86baa2dd5043077,0x40881fe2c608bf541a,0x5642fd4447f84a8bf5,0x365ea868feb151c3dd,0x23a47f542]
set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 280 773 [0x31274a55a89ccf93a5,0xea36a9c5cf274a9af4,0xa568ed23ae6f2acd0b,0x9412e5e559a17d9716,0x7dc9649da924a51ea4,0xe23348e94d7a155fad,0xdea474a6830aafd2be,0xf532f4ef5f3756d113,0x46c8a41756d1728f2e,0x46d3f2da47afbf50cd,0x48e18a996685654bbd,0x8b87149224aa2ac95b,0xeb0a227722ccc2bea3,0x62eb0a257722cdada2,0x58d6bd1862868cd149,0xfd0ac695d1862a66b4,0xc246a3d7d5b369853b,0x9d24cb5f5f7b74e1a3,0xf338d898d50a86138f,0x42b6d437bcc3e65d2f,0xaa7d6ca44d83f1635,0x7c4155126389bd1615,0xb5d7d4785854fad95f,0x3f0512638f3d15f53a,0x9c4230bb15d536b554,0x4d9791aceb2ad994b6,0x10ba431d8acaf03db6,0x74cf8eb2a6d7d3ffc3,0x168b91762e655d4cad,0xd0c452574efa2c5aa7,0x14d5aaa95]) (by decide+kernel)
def stopd8_10:=stops 40 [0x15143df12a2fcca47f,0xa1e3faab85fc758fef,0xe64e3fc768feabc17a,0x7e4363f9e98fee9517,0xc6e5516ea8917aa891,0xa1517f1de3faa16b2d,0x645d76545fc788fe,0x1e4580063c8006407d,0x6087d240018fa00187,0x1811f5380063e800,0x3e80066c7d003c18fa,0x18f2001b01f402506,0xf00063c800628792c0,0x7d0c0018fa0018e1e4,0x8d1f4003183e98000c,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 537 744 [0xd34f41970f430519f2,0xc8a1838e0cb80c1808,0xc20875fb850cbc57fb,0x8a18509aade6d0c240,0x7bbd0cb40c2c9babc,0xc58e618611fa5a0cc,0x6d7130c38b14e0c7c,0xa3ba3dc8f08640062e,0x318030f2bd3c52542,0xccc08664066223c321,0x4050c4068a3a834770,0x618996866a06243833,0x454fea1a7fe478fce5,0xf51e1732191018a0b1,0xda6b2191818a891435,0xe40ce00cdc95c19b1a,0x3d033c190cec0ce80c,0x3410340033f033e03,0x34431e1a192dbac342,0x68e068c068a066c13c,0x806960694069206900,0xd3cd61a716869a069,0x500d4c0d480d440d40,0xceae0d5c0d580d540d,0x86b606b45a1ac81ac1,0x35f035e035d035c35,0x98fa25836203610360,0x5b5976a1b281b201b1,0x3c3690368036703661,0x61a1837c786d606d41,0xd0db865c1b681b601d,0x63def90dc0278436f2,0x740373037206f286e2,0x7803770376037516c3,0xf806f613c37a037903,0x7f2d65c1bf01be9286,0xe08278702070063c3,0xb8384150e0cf6b0d10,0xcc786de070c5a1c28c,0xd1467f7cff90e200e1,0x389252786e206b40b0,0xc68c87187838b038a0,0xc1c881c801c781c701,0x31a86860724066e4dc,0x3641e86b6069c4a1a,0x9e1c98ce3c3890372,0xcb81cb01ca98fd4394,0x1cd81cd01cc81cc01,0xeeb750e74c7ccac1ce,0xd68760ce0995839e09,0x1e86e663c35c034f25,0x1d83a103a0039f038a,0xd433926f60e8c0e88a,0xa8128688074a07486b,0x4189e1c581ba01ae81,0x7ea1ca81d318f0e4ca,0xa03a903a829060e9c2,0x3dd6ea1d584f99183a,0x6bb70ce8991b587586,0xf5b7a1af1286a2068e,0xec7075c075a073e6a4,0xbe81ba98f0ebc96d0c,0x81d001cb81cb01c601,0xd901d881d801d681d3,0x3c03b41c1d993f35a1,0x1bf01bb18f0d2067c3,0xa81d701d401cc01c68,0x3b725b433d1c1db01d,0x732071c13c37703660,0x407720770075207420,0x87077807764fad6877,0xe1bc01b381a49cf0cf,0x3aa03a2039a038f09,0x4a39867e0bc3be03bd,0x6f03bf035f09c35403,0xf040f00d4393039003,0xe8c0e6c0f0c0f080,0xda81d896878a32e0f1,0x2fe3c9e1de81dc81,0x54db8696043c631e1a,0x7f3e0de4c786c04b0d,0x79407923d0f200f1cc,0x9613f5fc7dacb89fa8,0x6826be2f75a1e61a87,0x9af0d580d30f3d1b8,0x1db01d901bd01b401b,0xf38d71e1e68afe3c9e,0x2f56c34215f17bad0,0x1c881b112c357034d,0x9e1df01dd0f71e1ce]) (by decide+kernel)
def stopd8_11:=stops 40 [0x8fa0162b1f40038cba,0x87d00ac19e7d24015,0xc02b1f4011563e8056,0xac08fa0158374fa9,0x1f4c00563e8600ac7d,0x5565d80ac68fa0158c,0x55411f20096cbb00,0xc000aa9f63000aa9f6,0x554d1f600554c1f6,0xec007a97601007a9f6,0xc7d8051b2ec0208f33,0x208f53ec06e2ec020d,0xed200407d8051d2ec0,0x80fb008901f2002203,0x1203e4002407dce00,0x101f68301767901760,0x80fb0080a1f61420,0x4070fb0bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 381 975 [0x3d939e297b95294bb5,0xec9e932abda792d6d7,0x25e96b2a5ec92f59e5,0x12559a6d7332744599,0xf23b17a56859bae53d,0x6a42b91b938bcd532c,0x9d8ede593b1e6a9971,0xaf279fa715acbb54a7,0xf6b72f1e7e9c44686f,0x6c9ef92083207b2af2,0x9f25e06b12655e59a5,0x426e7c4cabcb34b20d,0x6fcf5c665506f116cf,0xf6fa851ecaa5acc49c,0xbd54f999493c9c5e32,0x32d6d1ea906e3af1bc,0xda534933da654eb762,0x69896e0c991bca5c93,0xf2a75bdad924cd67ba,0x9912a953add27b2951,0x94a5c93387911aa8d9,0x987a4de6aad924692c,0xc3c999732cbe54eb66,0xa83319797b22f44f72,0x3d51d4bcba94a5ed29,0xa979665d1672838793,0x88f2cebf62989daf24,0x9750b979cfec0667e2,0x791f2c94a59a2a0696,0x9b54a4dd6d56436a98,0xd47db6b64317a3b49a,0xf228cc7224288d16a6,0xbba96cd62d7987a530,0x2bb94a4569006b3581,0x3e9e8183dccf95dca5,0x577295948cc7228233,0xe7aba063775a9bb94a,0xcc3f62429086]) (by decide+kernel)
def stopd8_12:=stops 40 [0x3ed800407d8c0080fb,0x30cbb0080d1f601018,0x3e406c2ec004c97600,0x4d8fb007851f600502,0x5603ec04a147d801,0x7d801470f30028a1e6,0x8c1f6c000a3ec60014,0x216007d801468fb002,0xfb9c5801f6580043ed,0x65d960010e79960008,0x6c7d960078fb003f,0xb2c0301f65804a3ecb,0x3ec60c01763be00b,0x60060fb605801f630b,0x5d801ab2ecb00347d9,0x7a31f629a00bb12700,0x4a8c7d808cd8fb00]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 529 379 [0xa207820383727e62f2,0xa08a4085a730d2808b,0x45336f2c22f932a888,0xcc0f21a5811744540,0x60665115c115811541,0x5c045b045a04591d11,0x80446faff6be4ac3c4,0xf822f022e8e8868069,0x22b72c2af92a230022,0x3118497574446034d0,0xc08ca08c808c608c40,0x8d408d208d008ce08c,0x7446101fa88d808d60,0xf223780c46e1c23681,0x82390111c40788e003,0xb023a823a0e956e239,0xce88c408f06a23b823,0x7b0188dc08f4384793,0x47e1d11f407e447c04,0x904090209007847f0,0x302fce890a09080906,0x1890367e2440243824,0x450e8912264c238023,0x824702468246024582,0x90118407ca8233a247,0x204b122411f411c411,0x250124c12481244f09,0x30092e05d125812541,0x4039753ed84993d289,0x9360934091408fc08e,0x31024e92a0ace89380,0x4903c245823f823982,0x8940093e0924093c04,0xc25181944a204a13ce,0x268f2dc188ca4ba9f4,0x3316a28c2528e12901,0x2892609180900242c2,0x4025382530252024f9,0x9847404672d44d9c25,0xa0049b25125012344c,0x1387c5fcc4aa04a904,0x1238120411b80788d0,0x4ad04ac04ab1d1240,0x8644af049c049504ae,0x996ce2f843e12a4129,0x4b039f08ea08d20377,0x7b2e744b304b204b10,0xf9896c3a25a825a1ed,0x23b00f11a8d7b3bdd7,0x9625c0e896e0422538,0x811ac0a78cf55fe6e,0xc01e12a81258123c12,0xdc4ba04b910d61bca0,0xf20c0886b4b2bdf32e,0x4bb25d6d55906b62d9,0xbf2d544be04bd04bc0,0x30c13081304944c004,0xd0d6411834e2513101,0x62886b23ad2cab6c8d,0x7581a1ada9f6c1a782,0xcdb741583502513184,0x4a933035b950d61ba4,0x26381a912ea7d306a2,0x85d20304099006a64a,0x4c909f9f2e8bc35439,0x826512ba0c4c104bb0,0x85d40306322630265,0x50d696195de45f0d54,0x3130812f013341330e,0x9a03accae899e099c0,0x563c17580c20a89a20,0xc12f412e4d7bdd7c3,0x42ec0185154359d13,0x988097c4b7aaf86ae,0x50134c0626912da86b,0x1360135c1358135413,0xd826d01744d22d1364,0x26f826f026e826e026,0xe32d13881384138006,0x39813941390744d304,0x8ce89d003137c139c1,0x903289b609a809a420,0xe00e53edb513a8944e,0xce89d623acb6272826,0x3026e9289a609d820a,0x12665b08dfc27]) (by decide+kernel)
def stopd8_13:=stops 40 [0x3cd6008c79808d80fb,0x118fb180231f6f0046,0x231a3ec046307db00,0x65d800d52ec00d6976,0x41c7da40038fb0011,0xb9c0071f60110e3e40,0x33cc0021c7c800438f,0x9b1f600f0e3ec00e08,0xec07d809438fb003,0xfb600071f63000e3ec,0x3f2ec00e347d801c60,0x80b008f9002565d803,0x1f6025583ec01eb07d,0x8307d8c0160fb01630,0x439f6900023ec05,0x4800f1d69000419f69,0x12cc274016600cdcbb,11]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 370 1261 [0xe572a6280843595d2,0xc9032152b955b265a2,0x73452e90a3342fe6b6,0xe24ba5c90a3542f859,0x8ad1fad7deb89df132,0x624a65073f4afbd704,0xe4b50c0f294b2725a5,0xdaacf24cb952cf4ca4,0x265f3103133ca5cbcb,0x964c8b67ca4cf21729,0x4cc2ca5bc59f2f2cd5,0x3759fdd8b67b46e3cc,0x4b84c02f094a65496a,0x1e8952958eb2a59e9,0x2cf2971172d915320f,0xc020cd499e5280ce25,0xe4953d174594503019,0x16790a74d9552fa201,0x421a94b2959f112973,0xc5e4eb175599eb7060,0xb9ba8d2232ca65cd0d,0xca4eec48d13a474a28,0xadb8bf2e5b3e63d124,0x6832bb0d24332e67bd,0x9d4ebd9eca4b5259ea,0xa4e667c3a1bebef49c,0x3392cd52fa6b5e779,0x44a5b57de9393a52dc,0x747e97d05df693d9cd,0xaa49124a5ee56796a3,0x8395726e408101dfec,0x5756fbe41add957c94,0xe2f72adca0c08d05c4,0x3ab1bff9c44bc53195,0x1795688b978081099,0x4691e99f92dcdd810,0x34b694b8f56ed2c92a,0x98c4f72a52dabe0de6,0x13399954167b7c189f,0x16f2dad08a449ca0f3,0x38934a5a6]) (by decide+kernel)
def stopd8_14:=stops 40 [0x3ad200387da47800fb,0x3d52ec204017690018,0x43e879401767aa3d80,0x53ec0053843e8006d8,0xf2ec0057843ec0040f,0x87d800827a7d800a,0xd087d800827e7d8ed8,0xc0102ec004207d8015,0xc0041b53ec52c0043e,0x821f2017176017043e,0x2087dce0010fb008,0x60021c21f6001043e4,0xeb007821f60020419f,0x43ec0046c75803c10,0xc0010fb001301f6025,0xf6f00043ec004287da,0xf60020bc9f617e0021,0xc0010fb0010e1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 515 870 [0x5582d155c155854a5,0x972789dc6773c8559,0x2c12e8e64ee30b8a14,0x9b2e1568d45532ff14,0xe02ad92bdba50f6094,0xabe3df22af02ae82a,0xc563056205611e8ac0,0x3407a3dec565056416,0xace045661956b0610,0x6b11e2b51c8ad20ad0,0x5b8adc0ada0ad85dc5,0x347797b15c015bc5b,0x700fac19edda610381,0x5830315c815c40ca20,0x5d415d015cc072b2f7,0x60ecb3dd60c2bb0b71,0x57802c8aee4a20701b,0x2bd820302bd02bc80c,0x2bf82bf02be82be0,0xcca2c10af2f62c082c,0x60c0ca2ad81b682c18,0xb0a72f6a845841ef91,0xe0ae24a2ae0a8b0c0,0xe2b28b120b1006dc0b,0x58a1ec1f2f6f7c8b0,0x598e62ae8f458c058b,0xe9d861638163415c81,0xe459139ea2c802c79c,0x280b266a2c9020780f,0xb2e323770b2c0b2a0b,0xbb73add858e16f7430,0xb40f6c7a370dbce54e,0x59905982e96143010,0xdd858d056705d6c59a,0xf175b27c8b3607276a,0xc167816741670e5eef,0xd66168415a01680167,0x8b420b1c0ad20455e1,0x4eab045a339262d11c,0x2d885c130f700dc0e3,0xf00b4c0b4a0b480a1a,0x722d400c5d970b4e0a,0x2d582d502d497f8b1c,0x20882b082d682e2d60,0xdb8c4c3dd395457b02,0xe2d202eb62d782d712,0x5b016edc67be7ec9df,0xeec9dd2c4c5a005b10,0x5457c0412198ac4720,0x902d302d29761ba599,0x9545b3042301f2f62d,0xf853a8dc8b1813f03d,0x2870b621780c3de3e,0x73764c5b63c2da82da,0x2ba020999f8ad60ac6,0xb705a2059b39162be8,0x5bb05ba05b905b805,0xdf037105be05bd05bc,0x5945c5c105c005bf03,0x458825170c078b8405,0xf8f74730b52031660b,0x705c605c505c401e2d,0xdb22e49c93945c805c,0x180e9b0afc3af777b3,0x5992515d415b07b262,0x862030dc874985aa0,0x5d6c98b800b680b5c,0x515b4177b27adec5ca,0xab018b340b1e0b1206,0x416d416bc0dcc74585,0xf0615b81730172c170,0xe83622d28af00440f2,0xca05cd09b221181ba0,0xc5d105d005cf05ce05,0xb04321cf615fcb9585,0x82037515b59e55945c,0xc5d20585397b565e45,0x5262e281bb0e160067,0x84c3772d1750174c56,0x62ec0f62eb82eb02ea,0x70e45db15176817640,0xef84c5de397b177417,0x80b8c06f03858139e2,0xdb9cc2d61ceff178b9,0xb8bc03]) (by decide+kernel)
def stopd8_15:=stops 40 [0x3ac004307db00010eb,0x1191ec008c97600218,0x2415602417616a00ab,0xd8044d8fb007911f60,0xd1f6300223ec04a447,0x20cfb9c0021cfb0088,0xcb001f600cecbb9c00,0xb30d70059ce0050fb9,0x8f72ec4ec01760034c,0xd00a408fa401005d80,0x11f60016e3ec068047,0x933ec004897600244,0x1743ec2ac0023ec002,0x881f60023411f600,0x8005c0fb0890008fb0,0x823ec0422ec042047d,0x23ec0020833ec0043,15]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 554 1380 [0x53790c2f082e2b7812,0x1ce6ad262cc233d6d3,0x2ce17f8bc60bc40317,0x1727e3b0b5a6be2ce8,0x460aec0ae07885e439,0x8b308cf5b4d4de3b0b,0xf30cc5e5251720ab49,0x817a4961e2f402f382,0xa0bd8306d0f17ac17a,0xbca320e526c137d8bd,0x205900eff65517b808,0x4645f0018bde4ac0b7,0x5f41d17cc17c81717c,0x8601b916a01717d454,0x798179497c6676517d,0x1d16b84c1954617bc1,0x5e73c56945f805f7,0xbd03397c46745af05f,0xff2717b0f0db98bec0,0xddb2a8bf23b5285f12,0x17b4f099517e802c80,0xf64a4f569d0be44b5b,0xf999bd2d77e034b68b,0xf4b45fc157a1a56654,0x25079a59ce67de7617,0x12f69a1bbf6b6ec5b0,0xfa55cde66ef9aec5b1,0xfe3d2b374acb85a02f,0x6020601060005ff05,0x8e2618141810cfc603,0xc0c0b6e0b643d37542,0xb0a4b0c104bd98c0e0,0x60b3c30503048caa04,0xd33fe460e060d060c0,0x978b700b4b1860f00b,0x263230903088308177,0x8cabee4608198c280c,0xa4b0c1033d630b030a,0x6190618061725521bc,0xe0678dbb06eed861a0,0x2c33186c16e43553e8,0x581874187095486f01,0x33187806ab2cfaf602,0x258187c16e89d495b,0x8c404aa433c4ddd333,0x66311831100c6213cc,0x260625062405b314c6,0x1ca3141cb35462706,0x18ac18a8f33d564629,0xccf16ec785858c584b,0x683718a89461705fe3,0xe6d254ccf9fbf5cc31,0xc600c5e320c62e16ee,0x1980c63206313966a8,0x51860db8c000bfe2a3,0xd818d41b8c687861c2,0x6fb252cf036dfad618,0x63806343caca31b8b6,0x5bc063901ca2d9f32c,0x2a7231e0cc63b063a0,0x8c800c7e0c7c0c7a0c,0x73169816941904f32a,0x60a060906021e8c02,0xc700dc62b061d0619,0xdd63772c7f8b2e0c84,0x50cb432f8cefb73ccc,0xc32203218b79946f32,0x8106420635258c167b,0x22977c8b7a4baead80,0x83231cb30200655663,0x2543248a8c9032323,0xf0c6c0c5a4b1834183,0xeb3bcdd53770c11928,0x30d030703019e9546,0xbdb752c32502cb8316,0x3493b01002ac8c9672,0x75a656eddbc2df0b79,0x6832600c6212ed7a67,0xcf81dfe2cb8c8ddc32,0x4e058c0ad51a1ba5cd,0xa279594650064f16c6,0xcc168c6e0ca60ca40c,0x5bf1981660b1938062,0x32b832b032a832a00c,0x9f50c370632c1cddca,0xc30a803d03080b7229,0x795416186c1884f2ac,0x8dd3b76cc2cc832183,0xc93325aca932a6dcbb,0x4bb645c005b423d1b8,0x196]) (by decide+kernel)
def stopd8_16:=stops 40 [0x3ec04a047d8004d8fb,0x79f61420011f6b0002,0x8fb0008a1f600109,0x300023ec002387dbc0,0x9763fe00bb0008d1f6,0x872879801132ec0132,0x10e7d800873879800,0x87307db00010e7d8c0,0x3125d80087347d800,0x3ce3ec01771f200bb0,0x3ede000833cd600083,0x3ed8000833ec600083,0x3ec00419a3ec004198,0xea7d9e3802ec01e8fd,0x927d803d1fe7d803c1,0x32cbb003e25d803c7,0x8eb5800f1f728f1760,0x287d803c25e75ac007,30]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 396 1626 [0x4fe808326d4bc9253e,0xf80d806231aa018475,0xac54b27ecea35a8c0d,0xb04ae6bccc07926513,0xd366769b0380036200,0x1f6b2a24f959594f99,0x1792906caded56160c,0xc2f925493e267c8382,0x333fae881aa9e59927,0xb6e0e100f737a97526,0x903374b7795a316b91,0xae46160d6edf33cab2,0x650a99aa316481f32a,0xeef4ea93db9fba9520,0xd1a35ccd760e180c6,0x6e4e2fc544a8f52dbd,0xe200d909abdcc0800,0x195499aa8cf3b5cac,0x6e5abf8a955f4c2808,0xd72b038a0366053579,0x1d166c0f595caa33ce,0xf970c0f296ab99f4a5,0xf5340c1f2b3e40c9cc,0x1126144955dcf24b99,0x24e2b59f24b1a30993,0x2e4dbcf48b5a31981b,0xa026c27f8b6a31d81b,0xa5a91a3d599749b996,0xc76749825ab5763e5d,0xb754c448d03dba5564,0x319d76f1ba27da5af2,0x18272b1f6b8a5914a3,0x654a5f519ad2ebb176,0xcad74a56ba52b652b,0x25ed81c625679bc45e,0xdb39e838e4ac85e38f,0xc0e41ea893ca56492b,0x57d607240cc71f2afc,0xef126d41ca095f67b9,0x581cb1d499807a1995,0xcc0a5201e8267ca5a6,0x86a65b156073499981,0x7387132e0240605a1,0xe785429816861b156,0x9c0cc0b430d43362ac,0x4f146949b471569489,0xacfba403d12a423ada,0xdb4d6c0f166074068c,16]) (by decide+kernel)
def stopd8_17:=stops 40 [0x3ac01e387dbc0078fb,0x1e8bb0078d1d63001e,0xb1d6db017630e00bb0,0x1c6c7dbc00d8fb5801,0x254809f6300363ac0,0x9f60256e3ecf2c0176,0x9760251e69f6025481,0x28a1f6b004a3ec0085,0xc04a387dbc0128fb01,0x80fb17f005d800cd2e,0x4b802ec014c07dac01,0x70f30190bb0068e5d8,0x183ec62c007dac00,0x5d803cf2ec008d976b,0x482976009bcbb1dd00,0xe5d80b45d9b4802ec0,0xc400bb002c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 386 921 [0x9746b031f6b46af0a5,0x409eb90c359035880d,0x406355176cb8494044,0x2a0495044509c861ab,0x86946b325bbd459905,0x19ec52b0496044609c,0x44981d2e46b41c7672,0x41978197417e014b09,0x5c06b7018d6c0591ad,0x84e3b0d724a35c04c6,0x2e029682750262824c,0x271d86b830e6761cc3,0x931ae8172c14b81268,0x7a4a35e035d835d052,0x720d7e680c35f0568d,0x81b04746c031e670d,0x6bc05cc049b09c961b,0xc13ac1318127027258,0x82f40ce5975166814b,0x1b10665665ab92c361,0xd31a518941b14772b6,0x40363928d8c43c9c96,0x8946c932c6d35b9e36,0x43386cb06c61c961b2,0x36602e68298824f04e,0x7369ec355968d9a14a,0xa324e4b0d9e3a36719,0x38528d98137093e084,0x512ba36819836a2c36,0x9998940084c1394c36,0x44a21d2e46d11c9672,0x817441740153414c89,0xcf06d4018da67991b4,0x8c111c272586d52ec5,0xb12bb1c6173c14cc12,0xa0db00d740dae15a36,0x61b68746d9329670da,0x46a52b84a4044809ca,0x6db066101b39f30b0,0x41b5c1a941b34946dc,0x841b7c1b785baae1b7,0xeb591b841b341b8019,0x7419880627712915cc,0x1b8c1b881aec1ab01a,0xdd994ae6063720abad,0x38d780d5a0dba0cc60,0x432372928df98db611,0x6dc09eebdd68dcc0dc,0x30cca089273a8dc678,0x408925ae6b0cce5a57,0xe5d5ca8cca5ae63089,0x8cd43a519a80633584,0x6a88960cde0b0a15ba,0x712cb1ab81a2819b80,0xb96c3740373836c836,0x44b258dd40dd25acf,0xb018d9e4a33800c5d2,0xb41b681aa0b46ec06e,0xcbd2b74062b59ca61b,0x4b1bb8dbda25282260,0xcf2d1a2c19c45b8cdc,0x6f106f01c37780c6]) (by decide+kernel)
def stopd8_18:=stops 40 [0x3ec600287dbc0050f3,0x3492ec39c017600a18,0x3ec63c007d80b85d80,0x782ec00c7972f001a,0x5d804fd2ec0782e4,0xc048397600784bb2b9,0x1b25d80fc5dad3802e,0x7d8c0070fb7400bb00,0x2ec6002253ec01c34,0xc3fc6176300103eef0,0x7da61ec6262ec0262e,0x5c8c0015a7d8c13700,0xb0048b90048bb00316,0xcc6e40167107b0110b,0x21e5d80505d8016b2,0x1d8bb0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 473 1773 [0xdd2dd997e66064abad,0x37804ecf3688bc6f23,0xde633f23b670c0f50,0x7ac1bc4f2c75f1bd07,0x2b6aecd9a5919b3760,0xa5f4faa55b65196066,0xd48cb0dea4b70de426,0xf2b3ad060f70dec037,0x181ecbb3fcd2e6ac0f,0x6f806f727d3bd50346,0xd1bdc646f925cd189c,0xeb7768df0666cf65ba,0xd6fc6c0f688bb540dc,0xe037d837d1768ab53e,0x40d683dc5b7637e837,0x49a5d55722ed683de5,0xadd513674a89b03bb4,0xd2a88303a798bc6cc9,0x6fe19e7696d4af6b0,0x80838016f3c1f106ff,0xcd21ed4eb53cc38103,0x54a38283820f287033,0x1f0b03e403b6628e96,0xe0e0c538d98b5a037,0xe6655ad9159106078e,0x60a1c241c20795e290,0xb070a2d72df5eae9dd,0x1c28276798dfc0bc70,0xc3861cf911b30607cc,0xec0fa0385811bfc57d,0x63f1aff1c34e721b65,0x3d72e607d41c3875a5,0xe0bed65d7fb72d1237,0xe2003ec282c4f30e1,0x3484d96b03ee0b8e22,0x80480389128e203adc,0x6daef6cb181f81c389,0x5fa6dd9fd688da416a,0xb66901b2b607e4d675,0x71507140711070e1,0x719071807170716009,0xb016ca9be0607e8dfc,0x667d9b567f1a2268fd,0xbe41bcc88f7a3d190d,0x6fcc71a3296271c301,0xdc46f7191c509471b0,0x1c2870e3a731c7017,0x1c488f9b28607ec1bc,0xbeec98396ff6fb1c54,0xcb0e407238f9a8e3c7,0x63918cb87220721034,0xde67a0ff00fe9efbb2,0xa61aed6bf9b266f75b,0x9fa6881a2168f1a976,0x90f7cdabd44db366d1,0x1ca01c9c1c981c941c,0x2b5d931cac1ca81ca4,0x46260ff932aed5fad9,0x7da3b6a59aec6a65b2,0xab74cb90b66c99f968,0x23627ee3040000de4b,0x79a3a61cb41cb0bf1b,0x72e2ed0a66c59f868,0x4b6ec9ca0fedb3872f,0xc45d93a55bda6080,0x2723981ecb04060404,0xba9bd7db644d77a8e6,0x9b06875a386a45a926,0x732150654599e66bd,0xe6a3239a0ea4d8733,0x55aabbbfc736018102,0x26d90b04080de83c65,0x84b35ccfb3438d1bb5,0x707239b9ec3040a05c,0x96e8e6be9b20627a8e,0x87390a6629d8f366b5,0x558abfc0b209b2ea3d,0x2e4dd]) (by decide+kernel)
def stopd8_19:=stops 40 [0x69a3fc848fe00594bb,0x5fb02732fc613997e,0xfc858fe4e668bf2733,0x6ec8a16eb1916e7ca3,0x7e31917ec8e16ef191,0x76c8d17ec8c17ec191,0x1ee5d87b842ed207b9,0xec607b9761ee08bb9c,0xe68bb0f7305db00f72,0xfe4523f9148a497e1e,0xbd20a495f21a3f9a78,0x524b7149045f8a4842,0x7b01492bc524e16ef0,0x71fc89c2ccbf149305,0xb334f2fc2ccd34bf22,0]
set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 306 518 [0x412e0118011780f382,0xd1e19bd67639d0e150,0x70e9f3c7ee7cec5f20,0x762b8a8e2fa364eddd,0xec73c39f6d8387cf8e,0x834677ac73d3c8d914,0x874cdfb0a3733cf861,0x1cfcc639f1f62f907e,0xd041d000cec1473e15,0x3f07431c16b03a1011,0x51d1408e8806784dc7,0xa41e1d1c1d180cf415,0x4067c4ddc3a4816e83,0x67e07e9f31d2cf0e9,0x3a70ed63a684ee8e98,0xe8e0e880e820e9e32,0xce3a81cf821f0e94,0x997075b38ea22bba1a,0x3411ec3f737338ea47,0xcb88c108e8a0e846bc,0x570d080d37b0c3cdc,0x4c64d7bb5de1d2c1d2,0x83ab03aa9c8ea8031d,0xc3a983ac06b3b5c3ab,0x9b20c7551a86e47593,0x5f6e1d5907d475309f,0x75071d6c1d68e47561,0x75735e37f3875c2d6,0x63af0e57575b0b875d,0xc253e6d1d801d7c3bd,0x8eca0ec80ec60ec40e,0xd98763d5f1d8817dba,0xf91d88363b41e1d9c1,0x719b61d983b70ebc63,0xe1da81da417c763076,0xac73a29ebe3b203b58,0x27b9e9d8ed8791b277,0x76e359d8eda0e7423,0xfb9f3be41c347b476f,0xe77ac73a39c74d1b22,0x1dc0a6af83f3e98bf9,0x3b882f]) (by decide+kernel)
def stopd8_20:=stops 40 [0xf0b35492fd51c2ccbf,0x2ccbf2c31fcb0c2ccb,0xfce0b327c2cc217e90,0x5996e166089f0b3045,0xf181665f859942dd60,0x9a27c2ccd17ec02cc9,0xe30618b71df0c5b859,0x7bb02c18f7185831e,0x54316e5831a3dcb063,0xdc3021c7a845862dc3,0x60f7601871ee3030e3,0x71471fc30e347b861c,0x83bd206387ba47818f,0x4d842fc204317e9031,0x9ee18209e9ee1363f8,0xb8317e18817e18209f,0xc0821fa]
set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 300 1904 [0xd301d427bb1f3c9e5e,0x80750772298bdd2fef,0xc774077335f278ee47,0xb83bb03ba8f71dd4d7,0x7782980ea7beec63b,0x1dece498ef413c779,0xd471a3bf03be84f1df,0xef2e77ac9e4f38e301,0xe763bd82d23cf80751,0xe8cd70f00631dfc15e,0xf01d4f7c77f077d1c0,0x50780077e006a11bbd,0x85e01d4278bf9f4c07,0x75119dc9e2febe03a,0xdf713c7820781077c0,0xfb8075078309ef69bb,0xb7d5f1dcc01d497a6a,0xd4c1478403520501d4,0xe180da286a8731e140,0x6ac1beb4787050d541,0x788035801c3570d08,0x878b078a035901c789,0x5e078d0788058f187,0xc801ad1c8f1e7878e0,0x5f0bfe63c584e3c883,0xc3e1e4c1e401479203,0x50d80b7c794197795,0xcc0e5079635feb4795,0xf0b95c21b09e86f75f,0xe1e440d881e307bced,0xc60f3004776079731f,0xa8f360f34323cc8686,0x79d079c036607992e2,0x6ce0f3454479f079e0,0xcc368079b25f1e80f0,0x61bb1fa86d20eec4bf,0x2101b503d103d098f6,0x70f461a1b580768f60,0x1fa3d283d21c8f4443,0x3d403d383d30b63bc8,0x583d9a3d583d503d48,0x40f5a1a1b68a8f420f,0x9badd47ae3986dc0f4,0xbd0768779021b787ab,0x363d782f9279a1b803,0xdc41decc7395e1ec0]) (by decide+kernel)
def stopd8_21:=stops 40 [0x3dc304287bac0c10f7,0xc10ef0c10e1eef0304,0xf724f1fc3043077b00,0x862fe706287bce5818,0xd34bf983fcc045f89d,0xc0ba1ee1810499ee08,0xfc302e07f860440ff0,0x8a1eeb03023de1062,0xc302387bbc0c08f70c,0x8b70c08d1fe303023f,0x18b031ee1b216e12e1,0xc5bda0c5bac0c60f7,0xe18a183dc606287be2,0xe063dc35c2dc39c316,0xb7fc18b77818d1ee31,0x1c347b8c0c70f77418,3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 393 1958 [0xeb4347ac037509aa41,0xee0a3d884686ec1321,0x6f010f680f660f6406,0x7837907b517554a208,0x6f613c37a2a510f6c,0xf41edc5d4a8f700f6e,0xc0f702da1ee81ee40d,0xf761acecb837f3986f,0xf87000f7c0f7a0f780,0x3d787a85f20f6d9679,0x7e1c0806683e003df8,0x31f081ef065c3e086e,0xf10033417c8f8603f4,0x7c807c707c607c5191,0x3379f9c6fa8d8f9278,0x3941eecf0f960f943,0x8f6007080b571f303b,0xbedc7bc3c3e703e686,0x3e870a019c0f9e43f,0xf98731ef43613b147d,0xa0e18a6b7a747ffa18,0xe2b8f7c1be668fa21d,0xe1ca66f830220f0f9,0x7071063d2a1f48f1ca,0xc7d407d307c40d1efc,0x467e87180ab29ef8e2,0x90d1f601f5c1f581f5,0xea5c0b807c507c007d,0x4f547c63df438d3eea,0xe501c7077b6ac5bdfa,0x1f6c1f343591f68fa3,0xfdb03787b0c9e3e39e,0x421938f9053fa1c784,0x7a6eb91439029adc09,0x8f3eab8f92533593b,0xf18571aa0e44a7760c,0x35c3ee811f701f502f,0xacad8fa80fbe0fbc7d,0x7d50d7bfe303eca75,0x2ff6dae89c7e107e0,0x88d78fc0012617e3ee,0x8fba7f4daaad1f8c1f,0xd80bf96b42d607e13e,0xcc1f9408fc80fae387,0xae2b8fcc7f2d6eaa01,0xf901fa01f9c70fb20f,0xe19ee9a032c1f9c271,0xfa81fa402d8763d9ff,0xdfdd81e8a1fa01f941,0xc5770f620f947ecc2b,0xfab03e7ab591ec41fa,0x3f603ed068f6411a7b,0x30bf17f46cd44e3f68,0x9b4bcb4aeeb47ec009,0x3e69f935a16e83f69f,0x6e07ef3c3f70763d98,0x83f883f81f8b5b9280,0xb5e3ed83da1f17a3d9,0x1fc870fdc0fe60fe43,0x389fcffc19ee3a033c,0xfbdb1501820fe60fde]) (by decide+kernel)
def stopd8_22:=stops 40 [0x62fc3cc6063fa43c7f,0x4dc31ef986063eef0,0x5f8d38fe3030569ee3,0x17e58a3f86245e8624,0x63ff60c5fc888fea03,0xcbf207045ec8a8ff22,0x3982fd810397e3081,0x191fe45c7f207345f9,0x2f420b697e905b4bf9,0x85b4bf9c2da5fa216d,0x5f8c16d2fc10b697a0,0xb4d17e2da60bf602da,0xe20b20af0b51052bc5,0x45fc8e822fc148d97,0x3fc8f8feb5608bf5a9,0x1242]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 194 2036 [0x6b8a8a8617dba913f3,0x852ff3e6428780018e,0x52a5a98104330dc1df,0xa9627c790b8e83c03,0x8c56440930bf2143c4,0x1e28553012612a78b8,0xa917cc5c871f694522,0x682770f1817c9e0349,0x107de4f8d58fcf4afd,0x56c60b7bfccbb1e603,0xdd13c9367b8f289819,0xfbc39e95fad1dc3c73,0xf259b1e52b7bfc9574,0x6ded7f1e770f20fd44,0xd23864f87afbd27918,0xc400ea18a3f52eb0,0x976878e4f29988c46f,0x47e9cceca8f879613c,0x79a102c53b1055f231,0xa43a87f517cfdfee68,0x9b3fbaacc5727cc8ae,0x57acb91ddd5d47b62d,0xdc91ebd93b8ae9732f,0x1d0ecf1d]) (by decide+kernel)
def stopd8_23:=stops 40 [0x1462cbd9251fe48c7f,0xbf105245e882922fc4,0x1822f478c217a20aa0,0x3c65fad68ff24e3f8f,0xfc78cc17ec078cbf18,0xeaa58ff2523f8f19a2,0x7096e1c208bd0e1085,0xf181c25fbc0e12dd60,0x9a2fc384c17ec0384b,0x62be10bb482be5d870,0xbe5d8af822ee70af97,0xc57cc176c057cbb182,0xac117f2563f8af9a2e,0x78ff25a3f975bc2dcb,0x22fd21b597f2623fc9,0x1b58]
set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 109 2059 [0xc9289b58bd0b8d9395,0x7cc18a8ff771c4dac7,0xb6297ade491c517edd,0x97ded872e6983f7dc2,0x28a91448e21520aa71,0x45f65c1fd7cc8e2415,0x3820dc9f32ed690617,0x6ebf61d9f3f7b5caf7,0x518963270a4ed6d4eb,0x42b95f18fdb757fc]) (by decide+kernel)
def stopd8_24:=stops 40 [0x5805baa68fe6d6b0b7,0x7043a01ea11700b70d,0x83dd80e807b8c1d00f,0xe4cc7f1d00d1ee3a01,0xbf4900c1de91e403d,0x17f26e3fc9a8fe1030,0xe096b4bf3e71fcf9c1,0xf7580a01ee0824e01e,0x900b7097805bbc0500,0xc8ff72016e1cf00b7c,0xa017f2763fde805fc9,0x8805fc9e8fe4a017a4,0x432f520a197f27e3fa,0x50c217e28619e5ea41,0x8bf9c2865f8a1a22f4,0x2860]
set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 132 2082 [0xe3fbfd2160e31d7c85,0x59fa2f21976ebe64fc,0x80286597b5faeddb90,0x65fe72ff8855495e03,0x8e1c567773a80e0731,0x5a951718a0e1c5488b,0x2952b429632b42e3fa,0x254a8449d382215205,0x5fe76ea512234e0a94,0xd0a1fbada03802f316,0x27d1f7a5624f62428d,0xaf1bbe88a468ed7852,0xd665a9dd37bd5c69d8,0x1a8d99acc]) (by decide+kernel)
def stopd8_25:=stops 40 [0x2863fca08fe28608bd,0x60a197eb5e3fca28ff,0x8bf143305fb01432fc,0x97b2923fca38fe2866,0x81c65f871822f52071,0x2fc38cc17ec038cbf1,0x3fca68ff2963f8719a,0x7f9511fd6c4117f29e,0x403045fa01842fe54c,0x6047ed612b2fd53c7f,0x842fe5547f5131fec5,0xb17f58817e4b23f92c,0xd60410ff455821faba,0x1dec2b043beb02087e,0x255c7fac10c]
set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 145 2094 [0xb347db16cf97a8e6b3,0xeb0d193ba2adb9546c,0x57597a6c32e51abeae,0x70d5dd4e1ebd1ba46c,0xe3fb17cf9ec3a6c9bf,0x7b62f9f11acdc1e78c,0xf50f4427e6cbd0f406,0xea1e905cab859707c9,0x66bf0dc9f322ba5cab,0xada1ea0af0dc1d787a,0x7ac0443d50d22656db,0x41ed0f641ec9687ae0,0x67e86987b607cdcbe,0x43de3936110f7420f7,0xf21f00cf4c3df0d90c,0x343e119e9]) (by decide+kernel)
def stopd8_26:=stops 40 [0xa415f5a417e16b58af,0x4c117f2b23fa8a8ff5,0x81fe096bcbf1d31fc7,0xc2ac5fc2ac08ffac08,0x18bac5ea8b8ff2b63f,0xe5747fac48bdac48bf,0xded58bf95f1fd4562f,0xb2c23fada8feb6610b,0x85d9616f2ece54217,0xc5bc1177385bcbb16f,0x17617e2de5d8b7942e,0x6f305d8c16f2ec5bce,0xa08bf9651fe58c7f1,0x349f9671fd014a16e8,0x634117f386]
set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 82 2093 [0x980f94143e40d0f8c2,0x1f39b6cc83b19ed0f,0x723bceae30fa06641d,0xc1f4841810cd907610,0xfac6747fa1f510d1f,0xc80938d843ee2d0fb4,0x41e841e0afb70fbc20,0x208343c46c3f031eae,0x72bf43f3026e3f0c3f,0xf17caa41f0e5bd797b,0x10805dea41f9aadb99,0x1082]) (by decide+kernel)
def stopd8_27:=stops 40 [0x4f85f8c693e31a089f,0x34c13e306349f18d38,0x7f9691fc4cf5023f86,0x6e08bf1330d32de5ac,0xb47f04b6a5fadb8feb,0x997f2de3f899f82f65,0xcfa47f0c10992bd409,0x7b8608a047e860ec2f,0x24b714f145f8608a38,0x7f14f2c5fcb88fe583,0x9318b70c114d2fe5cc,0x2cbf5511fc53e317e1,0x8e2fc30410e3f43042,0x2fd6e4117b2ea3f8a7,0x19772fcb1c7f1712c7,0x221712f65e47f17]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 143 2114 [0x3f54a2aed58ab48b97,0x62aed48e365d9f8be7,0x9385208aba79c406b0,0x228bdc5e5d4ed93be2,0x38b02d428ac79c70ee,0xba4698bcc528ac491c,0xdf8a02e1df8ac80ba4,0x28c4b1900b84fe28a5,0xdc56fc8a34c5208cfe,0xa8e1c5188b4765c293,0x3b26fda3021c276698,0xe9e0f1c5f38cdfc7ce,0x2d3c99a314dfe4dbb8,0xc8a2933378d1b3872e,0x3377ea28367]) (by decide+kernel)
def stopd8_28:=stops 40 [0x12f410b897f385c4bf,0xc4e17e17e2e25f8217,0x116f2f63f860c82bc5,0x14f445fa22752dc325,0x52de706496f38324bf,0x86996e1821ae5bce27,0xba5bcbf8ff2fa3f860,0x8047f13a86e96e1921,0xb7608bf0458e5f860e,0x208b70c9045fadd8fe,0xf8a7822fc113a96e19,0x17e1925b9a88feb7a3,0xb75bd0c92dc324e16e,0x4b79810c92dc32556c,0x3063f860dc2bc324d4,0xbf0c118f2f453de17f,0x183e0]
set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 191 2131 [0xc5166d9f28c5664cc5,0x4852148de3e32660f1,0x83eaeb314922a3723e,0x98c5df6ea0d9945de6,0x2e04aba2b308e337d,0x170270accad4b999a,0x1a4145b61b998bb12,0xd3cdb3c8f2cfe38f9f,0x8e2b3c7cfb3f8b3771,0x2e09c6778e9f8fe86,0xa783c7178e9c66b316,0x9e0dd678c5f4d9c3e3,0x9c4a99ae28f7e76e56,0x8926832f4e8fc1839d,0xc023663f3b2017073,0xa99fc558f7e76e5418,0x83073bb892335ce249,0xb5f8a5b6e141a45d1f,0x626a8dd00b85445088,2]) (by decide+kernel)
def stopd8_29:=stops 40 [0x30e3fcc28fe183e0bd,0xe70bf3bf1fc307f17f,0x7f3163f8a7cc497e29,0x97e29f31a5f8a79639,0xd4c7f3ed045e8a7cc7,0x4976b7e08bd9911fc,0xb209045dce2092ecb1,0x63f9049c2ec2fc824b,0xf9b6822fe71b697f32,0x42962fcdb4e16f32a3,0x45f9429a997f32e3f9,0x29c2fca16664bf2850,0x1f65bcce8ff3363f94,0xbf5c11fd704117e1a6,0xf8ff48107d9fc08d4c,0xf01f65ecc]
set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 161 2161 [0x9fd4571ca0170988b2,0x46e9193df9e8e226ab,0x602e11f8bcf017051,0x998ac66fadf3c5a62f,0x9be2fa76c373315d15,0x870df171d3d9bd771,0x3e98a6fd317f3fe944,0x3a783c7178d5a792df,0xef1d3c5f38ecaa6f96,0x1bb9f37f18be71d937,0x9664e171d3c1e38be7,0xcb1d3c1e38be71d957,0x2f93b351f22ba3f773,0x35cec78ed72a8dcec6,0xd3f9a7e3e7c061062e,0x651e79cdfe7d8c5b2a,0xc20471f3ecce2513]) (by decide+kernel)
def stopd8_30:=stops 40 [0x98c5e960e92f66847f,0xf43a4217e1d360bd0e,0x3a4bf0e9445e874842,0xf874822f43a4117f38,0x6de5fcd287497f3463,0xbf0e9285f9b78fe1d2,0xd25f8749c2fc2fc3a4,0x5ecd38fe1d260bf181,0xac117a45610bd2c456,0x7f22b305f8c22b2fc8,0x7e588b4b79ab1fe6a4,0xd385b916942dc8b411,0xbf9af1fc79e6b4bf22,0x1c5f8a1e72fc79cdbc,0xc79c117e8879cbf1e7,0x1e7304f8c1e727]
set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 97 2167 [0x145664f7cba2fd70ae,0xe51c5fa6d9a3159933,0x916dd5dfacd1f6c5b3,0x2b3a6293acc55b670f,0xfeae148d90a4e155fa,0xf9340780d5b7792361,0x5f268bcf2153e47ea2,0xeba166b6cc3cf267c8,0x5366b6ce98a4]) (by decide+kernel)
def stopd8_31:=stops 40 [0x579ab8fe1d614a08fe,0x823f4297617e14a132,0x9c3dc5052943dc5052,0x1fe6cc7f9b11fc5052,0x410e3f422c294bf561,0x8fe14b20af9b51fc29,0x286996e1ae14a5bcdb,0x51fcd54117f3723f85,0xfed05297e08dbcbf35,0xecde8fe14b70af9bb1,0x82f4297c17e31e14a5,0xa5fce08ff37e3f852f,0x70c117aa0294bffc14,0xe2822f67147f9c31fd,0x17690474bb2c23a5da,0x8e822ec4742]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 108 2180 [0xfc2ac69979251152f7,0x8b9228a3128f271165,0x3294cc5db761cd90b1,0x7b830288fa2b32742b,0x48f7e8a0510cf6c23e,0x14575459bb8f9de204,0x8573c850a44688510a,0x71f3adf3b1f7c4dd44,0x2abd932ed45178d3fe,0x1a6cabcb3172e48193,0x18d9dd8c45f25e065]) (by decide+kernel)
def stopd8_32:=stops 40 [0x5d88e942ec284474bb,0x74d17630474bb11d38,0x8842fe7247f9c71fc4,0x7e6e270b7371045f9b,0xdd95eb8e3fae38dd9,0xaf1bb045f8dd842bd2,0x76578dd942bc2846ec,0x3fce58fe37668af183,0xc9085f87585896f39a,0xd65f875902fd7247f5,0xd608fe0eb0410fd5c1,0x3fce78ff083acbfa41,0xba0eb2ff107597f3a2,0x18fe1cbb09fec1d65f,0xe51450f71413e5eab,0xb08f97a80e28bf]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 78 2194 [0xd5634f993b9e4e67f5,0x769aa6a3970b899713,0x602c13157eb327b933,0xbc42f71e234c5dc312,0xb02c7ccf1e3b47977,0xe4f85265109c6bf488,0xa5ff831481fd15ffba,0xc810e0bcc625138]) (by decide+kernel)
def stopd8_33:=stops 40 [0x31fcb07c96e5827cbd,0xc5b84fc62f67547f9d,0xe88f8e2f675c7f0f98,0x9593e80e38bf09f1c5,0xdec04f97b3b23f8728,0x47cbdb05ae5b87cd82,0xba409f2f5204f97e90,0x5f87285896e1ca13a5,0x16b96e903e4b7481f2,0xcf2f67747f9db1fd2,0x70cf2dc3e433cb709f,0xe10bd9df1fd0247f2d,0xb84f842f427c217e23,0xe58fe10b5cb70f9085,0x88fcf197b3c223e5ea,0x8fae597b3ca23e5e]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 78 2204 [0x5678a2eaee5517eb85,0x75021c16de0c5b7dbc,0x862911523f8a42a4d1,0x4e2349528a45625693,0xa8babadd76c7f1495e,0xbd8bbddba9a0fa8b77,0xecd7b773f7b268fcbd,0x126dbd]) (by decide+kernel)
def stopd8_34:=stops 40 [0x5e85088f97ab047cbd,0x92fc47ca17a23e25e,0x5cf1fc27d734bf09f4,0x5e84f942fc28427cbf,0x65ecf484f97a13f3ce,0x125eab584f97a13f3d,0xb9a5ecf684f97a13e8,0x813e5eae784f97a13e,0x9f12f2f428427cbd5,0xf1fc397213e13e50bd,0xa10f92dc39446cbf9e,0xcb68bf9f31fe7c47f0,0x447f0f9285b9e08fe1,0x2dd7443e4b73591fd7,0x92de7dc3e4b70f99f5,0xae9842f67e47f0f935,0x4fe8ff3f63f]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 79 2217 [0x521491f57452179745,0x6d9bdff16de293a724,0xa42eb76e8a2f9fbd9,0x8ae1522cf90ae90ae9,0xb47574c422693c623a,0x853b08ba226699f278,0x4e8ec9c468a292a713,0x2d70a]) (by decide+kernel)
def stopd8_35:=stops 40 [0xf2ecb117976baa10bd,0x848bcbb22f085da422,0x597f3fe3f917942ec2,0xfe81650b7a011fd220,0xa5bd038ff40a3fd018,0xff4163fd048fe16246,0x28a10bf4828a5fd068,0x45e8a2822fc515117a,0xa111452fe83c7f1450,0x14bf5d71fc51575cbf,0x45385f8a2942fc2845,0x1fc514d17e30514bf1,0xc61b997e6e608bda13,0xd0b8ff42a3f9b99a2f,0x217e905ccbf2c2e65b,0x5cc]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 104 2232 [0x175ae356dccff2f64e,0xdb161f4c57b2862da1,0xf6c516ee32668c5e5d,0xe165f215edd771c3d1,0x60dc2cbd3148d90af7,0xa70fd6193d3723e458,0xf1b3db17ce3670d5d5,0x861369a3365fcf5a7c,0xf7df159f247c8aafa3,0x2bef91bef90b]) (by decide+kernel)
def stopd8_36:=stops 40 [0xc2dc5cca16e2e608bf,0x2e668bf182e65f8b99,0x238bf143d25fd0c8fe,0xf8f4842bd20f495e3d,0xf495e3d208bf443d25,0x97e4ee3f8f49a2bc60,0xf756c27f56c2ff504c,0x70f715a8a1ee2b5023,0xb51a3fc60ad47f8ad4,0x9f517f43a3fd0d8fe2,0x517eada3f8a6ea2fc4,0x5021c7e845ea2fc357,0x9593fa84acbf56f1ff,0x5bd0f8ff635023f750,0xd108ffa82c4b709dd4,0x35b085f]
set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 132 2241 [0x4ef7cb9178fdf27abe,0xfa64e8e1b8bdf297fa,0x2f4c2ef7fdf2ff5fa1,0x3ec6f628ae8b4deabf,0xc575df274bc4986297,0x66fdb15a3e27b8aebd,0x2e317bc30b445a6e2c,0x8377c1e691088ab147,0xe84e2e77c0439ae9ed,0xfc85f7c18bef8b4e5f,0x18d37bb85710a8c529,0xc515c117452871518b,0x46f6297af7]) (by decide+kernel)
def stopd8_37:=stops 40 [0x576a2ff5102fcd6c7f,0x8afd40821fa8b5043f,0xfdaa415faa417e16ba,0x470df85a8bfd1a811,0xbf5711ff502346fea,0xfacd470f7d5909fd59,0xfa251ff508d97f4463,0xdf16a2fed6a2fd5cc7,0xfb517faae17ef35143,0xa8bfd470d1beeb517f,0xd422c516e1aa28b7ed,0x38f7182871ee2810e3,0x871a3dc50e307bb014,0x70b740d045ed138fe2,0xc45023f48c7617e81a,8]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 151 2257 [0x7a62e54c822f34c57b,0x308bbc63cbd77d317c,0xe45275de28be28be3a,0xd3e518becccd6301a4,0xc290aea78d5f7bbc51,0x78c57be628228dc2b9,0x852f3ddb67d9f7c8bd,0x550894aa7efa32b466,0xa3464e85f7dc28bee1,0xd274e9abee712afa2f,0x5148c38b460e948393,0x7230feb464e8fec862,0xb3ba5af47ad9d2e859,0x3d80e5f6df0ba9fa1,0xc66f2c70e0fc9bc9ee,0x4380bc0b]) (by decide+kernel)
def stopd8_38:=stops 40 [0x2311460ef2311470f7,0x7e28264a1ee7de28bf,0x1325f99e8a2fc50d49,0x13270f71413208fdd8,0x13260ef6028264ef14,0x7f1a91fd484264bf14,0x99045fa20992f4cf4,0xc2dde04c96e13208bd,0x13260af601325784c9,0xdd4a16ebb237aec8fe,0xf7375345f8c3752fc,0x11fb45228bf3f3145,0xd83527f8ad870f715b,0x144465f8ad857e7f8a,0x3fc60ad87f8ad850f7,0xa2b2fc85f617e2b61a,0xd83525fec045fec]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 190 2275 [0x7af6777cefdaf074a3,0xba6b297e651a65ff38,0x97fac1f3749de66980,0xdf0fc80f61bdc41e6c,0xc3f22e5fdcbbfe7044,0x1446c1df779ce85df4,0xbc088dc73b7507ceae,0x11c02c69f72effb911,0x750253b08e81db8a86,0x9b84763cebbef92744,0x483704bfd7cfecde1c,0xec62dfff32ec93f387,0xa9fd09deb2743f7464,0x2146fd787d4e5c9f9f,0x5eec861fdcee4e2a7e,0xd33bd7ce9947c1a7f,0xdfc88ee7885743e753,0xf66367e5ee293dfeb8,0x5cce24281ca9f24e80,0x23d0]) (by decide+kernel)
def stopd8_39:=stops 40 [0xc2ff615f97eaebb0bf,0x17e93617e4463f911e,0x17fb0a16eb3616fb02,0x47a9108efb0d17e336,0x7c516e585023d52161,0xdc616147b8c18a2dc7,0x68f72c28c1eec0b0a3,0x7482811fb45a3f9614,0x83bd20a387ba47828f,0x33842fc204517e9051,0x9ee28209e9ee4ce3f9,0xb8517e28817e28209f,0x7bac1410f7140821fa,0xe1eef05043dc50428,0x5043077b01410ef141,0x4428a1eab110a3d4]
set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 255 2296 [0xbb0eec64cff66f2c7e,0x82f4bd3a5e1c07b29,0x92b11f0f047d8e847b,0x37943b807b39378471,0xd80e768dc4cb92a66f,0xcfba39798ba1e1dc03,0xe9b3acd5f44801901e,0x1ec7fe5cba2408b7c,0x9b791448202f5eee87,0x7f724b80953ee1abd2,0xfd24fdc3f3e0254471,0x4a2d117e91440951c2,0xdd0b2687f595c7990c,0x4dfbac809539f2b89d,0x91340950351d89a5e6,0x2d45be4deafc7cbbf,0x4a357a6df464a9438b,0xdf2150e9b3bbfe9bfd,0xac83eb197f899aa7cd,0xd5e5e77d9874dc02e9,0xcd239458ca7f017c9f,0xfeb2e6eabd26a44244,0x4379a48290d079b2e0,0x13f87c6c230e2f902d,0x13522b64d5fac9a021,0xdccfe157a52f1555e5,0xb70e46fd23b164acc7,0]) (by decide+kernel)
def stopd8_40:=stops 40 [0x3f510a387abc4428f5,0xd747f4428d1fa3110a,0xbf9c28a1ef3960a3dc,0x1af1fc6bc117e27628,0xf8a05d0f7140824cf7,0x517e281703fc502207,0x8a0450f7582811ef08,0x1fe2811c3dde0a047b,0x2047e8a0468ff18281,0xc5023f45021753f455,0x51af145e8d7822f46b,0x7e8a05d0f5140824cf,0x3f42245023f450220,0x1408f5842811fa2817,0xaf05023d4502287aac,0x47e8c1408fd1408e1e,0x97145a84b8a2dc5023,0]
set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 314 2343 [0xfff6cde6a5ffed9bd5,0xc5f73426f64d0febe6,0xbc1045537c39732e0f,0xe574a899d977387480,0x7f6e8d268c7c8c959a,0x6cbf8dfd09deb4ba1e,0xab99378df1fc1f1be6,0xf718b27be3aa123676,0x8737dbd3361d26e9b3,0xe22ad19dfbee37bb21,0x834d9f6e8e1da269a2,0xd970b277ae5d234c1f,0x58a2418ee7e9f07d4c,0xc852f789eceac7f61c,0x21f4b6fe87c1402f18,0x31c95968958b875624,0x14e68930e2cd4602f0,0x386528ff7dbac663e7,0xe8ecfefa8e2431f703,0xd15150e2fec93c93b2,0xdd6358f8d890e1ff2f,0x5a8ec38bc64cff776a,0x1102c7eb8a172f0e0,0xd202f02c5c3f8d8910,0x29442d30ff4a1c59b8,0x30fb8170338fefb797,0x6f166a3870178f7d12,0xb3edfc9170e402f1b6,0xc6ffa2469f70378651,0x7448e009425d1b390a,0xe1e5e1c5bff20654f9,0x950ec95a6247804782,0x1c9c8d051fa534e680,0x4f4492af025434]) (by decide+kernel)
def stopd8_41:=stops 40 [0x307b8c5828f71590b7,0xbda145b9f88a2dd60a,0xa183dc60a287be2145,0x3dc55c2dc39c516e28,0x228b77828d1ee31e0a,0xe1eee8516ff8516e59,0x8c147f8a3868f71828,0xb1145f8d88c147f879,0x517f7860a3fc6c47f1,0xf7cc28bbcc3051f778,0xbe18282b4f71826e28,0x26b1fc513597e289e4,0x8b64bb1448bd1448bf,0x28bf21f1fc87c517e2,0x8fe7ae28bf5028bd50,0x76145f9eb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 361 2395 [0x5ac93a53454cbe91ae,0x9a34c9d24a9c523077,0x5f69d9275e512fc564,0xd0396afb49198a377f,0xcc46b69cb2a355a8f8,0xba55b4cef2c4a52d01,0x6a7d48d75170aeb5c6,0xa25300658312746971,0x78a34a45700ba24190,0x68ec950174129c02d8,0x6b33e891bbecea7f57,0x4e941522a755da460f,0x5822eb658c592fc5a6,0x42ab4bc40e44b21a20,0xd189505a03708cee8d,0x8a624188b623dadfb0,0x7a6a9f552b1d55a4a4,0x2a4033c18ba9bc52ed,0x4698ae7fe48c193851,0x452e62f12a8030428c,0xf3f117e44e43712ac7,0xcb164226296d11cc5f,0xdf3f13d30f9389f987,0x4b8c520a0fcdae954c,0x9566b1408203cfd4d9,0x8c280ba11441a4698,0x25f8a54c9e226a9851,0x49882b62ea649a8a53,0xd28d306d1662225780,0x5701740bff2619df16,0x5701740950d6fedfce,0x5fcd1de5896004dee2,0xc51b0b2e670bff2a59,0x1f79bd2aece12a195f,0x2a99ffcb12c401747a,0xdf5ecfe77cde2bbf6f,0xd07ffed79ead79be1b,0x7b35effc6e6f86f712,0x68ff9a6737e3b49e80,0x80c478e526a7338ca9,0x5a3ecf0f1c7c4b51ff,0x27693d25ffe3876f2a,0x67e80844fe112dc0b8,13]) (by decide+kernel)
def stopd8_42:=stops 40 [0x3be579609d2de8bc7f,0xf4858c1de9060cbf48,0x311fcb0bb97610258b,0x2bcb0ae96e3ca58bfa,0x5f4663f96f85d8ef84,0x60d72dcb482bc2d4b1,0x823dd03c7f9c3064f9,0xdf045f9608d2dcb046,0x1fc60c113e30608bf1,0x58bf21d1fca947fa35,0xdb2fa8dc7fcc58bbbc,0xe5862cbd2c4f25f165,0xb16c97658917a58917,0x9417f4723f961b92dc,0x147a3fd1d8fe5]
set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 131 2308 [0x5a60d9579daaafefc5,0xf09720418233498b09,0x193bcc4ba29841a13d,0xb255054d356cefbf15,0xd55546776f5b3b5793,0x70a9a2c98c11c39dfa,0xbaa4a9131a23ab0e4b,0x8e0a4c69f6dd45247f,0x2b09900a4c704c2b09,0xf313243610804c584c,0x438dba28ae1ba3286e,0x921c3d089980630042,0xb793221320131e1bb7,0xbf54515efbd8561334,0xdc4d01d361099f4ef,0x14572ddbcd921e3df]) (by decide+kernel)
def stopd8_43:=stops 40 [0x5b893822fe8fc49cbf,0xaf5231fced47f12778,0xa412fc49cc15ec049c,0xd20a697e29a08bf14d,0x84716e7b63f8a6ac2d,0xb70d58c5b89ec62dc8,0x7463dc22e316e12718,0x8e8c60f7603a31ee30,0xc7b84ec62dc746347b,0x6317e923183bd23c8,0xf735d045f86bc62dc2,0xc7bac0518f70412718,0x978c5bd21ac2dde028,0xe16f92316e26f18b70,0xfdc8c5b873c62de915,0x19a31777a317f48e3]
set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 139 1246 [0xdba973710b3fe39fc5,0xc2648a60cbd6f24120,0xb84e70526502464264,0x2550462932609d0795,0x33bfa2b30d525b8355,0x8490111c3faf992005,0xbdb932c3a165c4ca9c,0xc5240ca61f1204391e,0x48c18d5265c26489f,0x123253e648d1ec64cc,0x486b38b3fbb5cb9328,0x7898c0de61f9c70e49,0xb24a8c7cfb3f459252,0x307545fb9bfc4cc8a8,0xc0a4cc8e17e93321dc,0x9de0a4cd0e72a289d,0x6702478266ce769330,0xae2]) (by decide+kernel)
def stopd8_44:=stops 40 [0x28c5f93cc62f8f747f,0x18b72d98c5d928c5e9,0xc5ba88c5fa928fe373,0xf9bbc62dd49c7f4118,0x213d2fd109e97ab063,0xf5dd0438fd0427a5e8,0x17e1aa0871fb49238b,0xd50857a40d52bc92c7,0x2f4354117e1aa88bd0,0x3f9258ff4963f86a82,0x840932fd204997e332,0x71ba12668bf181265f,0x10e3f6934717ebbe08,0x1972fc22c10e37422c,0x3e11610bf481165f8e,0x45822fe70459]
set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 125 1266 [0x65871bc22cfe4ca841,0x7958a29133a07de6f2,0x72a27c0155c6ff09ec,0x5263436ad526782634,0xbc63145ab164cf0ac,0x46c0e47235c2fc9d18,0x721d9743a3b9bf9b9a,0x13f8e49a011c99f08d,0x1e24140087b751e20,0x93420a4d084c70e236,0x931499af7876498e0d,0xb9bcba65f8b4c9e1fe,0xb4737a76f23641518,0x2688236c57a39b91b4,0xb99e4c9a31cea7373b,0x6791b25bdeee9767]) (by decide+kernel)
def stopd8_45:=stops 40 [0x5fd2784597e116089f,0x81165f8cb8fe11632e,0x3f44ac717e11668bf1,0x438fd488871fb6010e,0x8408e2fd20e3077a40,0x79fa3ca38bf1771c5d,0x71ee3b61071ee08706,0xab8717e40717e2ba10,0xc77820838fd441071f,0xf07176107183bd8041,0xe2be40e2fc2d4715f,0xd440871ba8810e3f64,0xe3e503d117a81e38b,0x8871da16a8871fbf11,0x29038ed452071fa16a,0x7e8871a3f46221c7ea,0x2008e2fc4ec71]
set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 194 2468 [0xe6e8e3132991ca6f6f,0xa264b434c2818af73d,0xa6e161965b141ce74c,0xb0a1005ed3159e40d9,0xbe1cd9dd32e7c59b0c,0x4650f8c58bce2849cd,0x6739d38628500339e,0xfaef3019c142c65df4,0xa326fc586280ce0479,0x231b180bc04453b166,0xef9f917ef3f336134d,0x6fe869f314300c6464,0xedf91a5c8450d031a1,0x45adf22dbde3cbd370,0x1e0636321a7c8a1c0c,0x44514400c70f2308a,0x485689ad1349bf1519,0xcdd9ea84462cf28a31,0x553b464aa348a45551,0x3114221128a33b4884,0x3c57798a2203a7cce2,0x3ec3e7f9a38a24069b,0x1cc513]) (by decide+kernel)
def stopd8_46:=stops 40 [0x8d0438f70ab0438f7,0x1c7ef80438fd8438bf,0x10e3d410e1753f6902,0x80e3f423410e3d42ac,0x43b81fa1120871fa08,0xf46021c7ec20438fd0,0x8c1c7fd288fe0871a3,0xef30c1c7dde1c5f879,0xa4f238bea531ff30e2,0x90e2f490e2fc62c717,0x717f4aa3f8e2d92ec,0x71fd04c717aa0717aa,0x872f69647fec38bfa5,0xe08a1cbd0450e5fa22,0xc16f601043b4a1ca16,0x574be5fd8a5d2de96e,2]
set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 268 2352 [0x208e1cde5946e67287,0x8f1f46eef239a2fc4d,0xee8e6e2d1dbfc28a01,0x36479e933e13620a2f,0x362d1fec38a2a13661,0x9b426f0ef594628b87,0xfc8a307dc5f91c9400,0x178379ffb93400bfa8,0x164da829fe0cdc3a30,0x26c826a487017826d8,0x68c7f45f91da261464,0xde326dcfb8bcfb9f14,0x34e23170fcfc8bf61c,0x342dce28d98c088019,0x2530250147026cc47f,0x94d9e4dc1c8ad030a4,0x3725317b3ec2910047,0x6f9865fff6ce8acf31,0xcf9ffc6a6cc347e7e6,0x70c08229a365d4e1bb,0xa03394ffb6d62b3acb,0xf6f15bf679370134a0,0x8cd679e5ba8c2f4dbf,0x26583bd2a0feec1908,0xbe9533decbf79bb7a3,0xde04dd877364dd0df9,0xc543199b6fd999e8e4,0x32223e8fccff1bb7db,0xc8e1d1a8ffb9ff3674,0x8fb3e1c7c0620da365,0xccf26f4b7a3c337d1a,0xbf09be21a16ccd37e4,0x2311840673e84db3c9,0xcd65cb61e7fc19de43,0x5270016b62]) (by decide+kernel)
def stopd8_47:=stops 40 [0x827c609593e25608bf,0x5baf08fe37a378959,0x9f4117f6034cb70d7b,0xea7ed8a408fd27d1fc,0x45e93ed8047ed8042,0x10499fa4fb60bd27d,0x425ec17b6023411fb6,0xf698c7fa611fed582f,0xe3c360bda651fec782,0xddeb05edeb05fd338f,0xda8b05ea8b05fe6b05,0x4920af4825a5fa4f85,0x1625b84ea22de9a47f,0xde704e97e10288bf44,0x35cbf9c1625bce09d2,0x90]
set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 99 1352 [0xc20dfb2f3a4e08e973,0xecd149c509c409c309,0x182cfd571a4e008ff7,0xe7193800a4e39f4527,0xd72aa8bf73e4e40a8b,0x1e2704bb14dc7b5516,0x272827243454f3c031,0xc9cb1de6fd934c1de3,0x393920bb64e684e610,0x83bed2728c7272c778,0xbc7db2734c66fc3939,0x3b1cd57939c2aef0fe,0x2b0e4e89693a0139e]) (by decide+kernel)
def stopd8_48:=stops 40 [0xb2bd206996e9035cb7,0x91054bf9c1024fa413,0xe96e13a1ba5b9198fe,0x8408ef4811a5f85886,0x8b709d045fa48457a4,0x40822fc105896e13a0,0x9d2dcfdc7f081044f8,0xb84e96e13a70b70bf0,0x4e9fb96f4d613a5b84,0x57a47970ef481ce5f8,0xf4205e17e54e3fa4b8,0xa4f05ea4f05fa418f2,0xa6f1fd20f097f4da3f,0xc9347f48e8af49f8bf,0x4bb081205f8409c2f,0x81a712fcb2c2]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 210 2514 [0x78e8f9a3f3257938d,0xf163f3fa1f18a2b8d,0x6af364d6323654f154,0xc5511e8bc74e337d51,0xc5520292021821f1d3,0xf3f3363fd3d99471d3,0x8f4293021939a471f1,0xc640d8d1b321a9e2a9,0x3a3f060e7732a9b87f,0xbe1d92bdce249a0e15,0x6277dfb95068e3f700,0x1cee2254cd73927135,0xbdccf6541c9a747e0c,0x18077055605afcd96a,0xd387228ce697db9691,0x6155c16bfa7458dd5f,0x4dafc22b62a3339a44,0xaae57ac458fed157bc,0x17c156048cde9da6c3,0x59095f1fd3335a4360,0x3008ccd690d805f05,0x1ff9ee08d306af8fdc,0x5cce62a7bd77ec4df2,0x537d193216e211d68e,0x2bf8ffea440770]) (by decide+kernel)
def stopd8_49:=stops 40 [0x5dce1772ec205614bf,0x8bb976f05dcbb17704,0x5dce1762ee2f25d85f,0xc7f379045fce3792fc,0xf1e5045f9bc9c2de9c,0xbf1e5a772fc7969d4b,0xe842bc794e17e3caf0,0x819e77842019e778d,0x679de1033c6d4ef14b,0x19e5b86b86796eb820,0x7fa791fd784117e1a6,0xff4fa3ff80cf2f69ec,0x6d78cbea81085dd3f8,0x36c4fcbf1db0db2fc3,0xbf5c1b65f86d902fc,0x4a832dc254216e12a1,0x441b610fd3fd085f8]
set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 142 2534 [0xf18a37b5fb9226fd32,0xf60e05738e69be9363,0x6c8b1fcdc52afc5c7,0xa4cd54d571b9c2cecd,0xf3b68cd27c9276ca19,0x1e641fd7cdd48923ad,0x3885226b34ff104229,0x8b6bc6d16d889a0f31,0xaf2428ab613df2f62,0x12e62ae86e5f48a2ae,0x7c1522b1e4de522af0,0x37b97d232a304d7b15,0x4323b15807b18bd28c,0xdbdd388bd9252f4be9,0x1222b09ca]) (by decide+kernel)
def stopd8_50:=stops 40 [0xdb0410fd0db0410ff,0xdb0860ef601b610ef,0x5f853902fc29d794be,0xe5f8538da97e29614e,0x4ac217e4fe10bb5c14,0x785382087e9b0842fd,0xf853843077b00a7087,0x9e96e12e10bd097085,0x5bda085eda085f8ed8,0x42ba5ed428fe2ba27e,0x2dc574117a2ba08bf4,0x7210be15d385b8ae94,0x42f6f042fc2f4217c1,0x4fc2085788a842eef0,0x17240bf5c409f14b20,0x5f05e902fc2e4817c,0xbc40bf0bd2]
set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 161 2560 [0x365f523c8ac4432361,0xa7ca4456402b1158c2,0x5cd1ef6468e3e1594,0xaf2da3c5671ecbc2b3,0xb48908ad03d700c410,0x5c9441a45955ed1e42,0xa2b7cbdd315a8352f6,0xe2e4da47dfe2e49a45,0x1189c4042056b16d23,0x657aa2b8051f722b78,0xf7eacc0c2c10eefcf1,0xb0b0a1e2c4e160c257,0x555c2c3811189e2d30,0x7b4baf6e27044d162d,0x8e858d0242c61ea7eb,0x3610d92f90b1c04a2,0xc7351890b2473164,0x85cc08b359c526c21b,0xe512e604589d5222c8,0x2b891b]) (by decide+kernel)
def stopd8_51:=stops 40 [0x8815e22a40bbbc40bd,0xba2960821be88817f0,0x217aa0217e2960821,0x57a97842dd4b4216ea,0x821beb86d49f13b08,0x67c80857ae0410dd5c,0x5125faea872fd70430,0x8bf9cb89f5c88bf5d,0xb89f5d20af5c089f5c,0x17646610bf5c609f18,0x881043f4209697ff02,0xd2334410fd440821ba,0x43e48cd117a46610b,0x8821da8820969fbf11,0x1ae10b7452021da16a,0x1481043fc206996e]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 203 2585 [0x6c16483610e02e5af5,0x74e78c5f5ba2cb9e28,0x5f9a650f011717c728,0x5f859b0a200a1f026c,0x638b38726c21e0a211,0x31c59d0d94440b80c4,0x20b407317167c5459e,0x6722e1362d08178944,0x2894e4251206c95144,0x7944c045a302ef1688,0x175153bca2703c93a7,0x2d201e4a1e1de5140,0x10f9b6efc62e1a650f,0xb094521b17e56e2d28,0x5851508f0e5f9f917d,0xa6009e029402200251,0x2fc28d9f4dcbc0df45,0x160ef16a0742b65160,0x681288477cc45ac025,0xca1d1937eca2d1de2d,0x651700f7d72f651400,0x3945c72ef7b8b9a2eb,0xcc7ce6945a72acd8be,0x694621328b428c028b,0x8b828cc065191c9bf6,0x3934a340a320d175b2,0x311dff78e51a04ca33,0x851a82d882d80abbca,0xfa51b02d906fc514]) (by decide+kernel)
def stopd8_52:=stops 40 [0xde11a10bf08d0410ff,0xfd840821de1120821,0x87e820841a7e92041,0x1043f41041753f6902,0xa0821fa0820499fba0,0x40821da1120821da11,0x1fc714217a1048cbd8,0x11fc25c2bcaa47f531,0x85f8c7842f54cc7f2c,0xf8fea6a3ff8085ef80,0x7a3c210bd1e1085f9e,0xfc73c7f5371fd79c21,0x842372f5d042bff042,0x610ad5390857e6085d,0xd96dfc2ed04c217a31,0x16bf0bbf825a5]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 176 2602 [0xc48f1e1e7f54d9b2fe,0xf8a303c58e5179b70f,0xb639c7e71c2f4dc455,0x51663e328dc078e6c5,0x19f9faa7cff2ac3cd8,0xb73dc9b788a51c851c,0x3dbc737f4a3b0a3a05,0xeda7e128f07bcede3e,0x3d3c51e06de855555c,0x3b8a651f1f40ee0a,0xe44363f38e6fcf716e,0xe7b6e716ecc628b56d,0xb1c5bc1ef38c516a9b,0x5de5179ced1c8947e7,0x46053fdb78e9e2de8f,0x2b89d6262e9828b7c1,0xa00ee0a85b4f4c2ea0,0x8bae0bac214d3cb0ba,0xb8bb40a2ec828bb00b,0x74578bb80bb60baa28,0x9c80c01ca425a78617,0x409326f68434eec2ef,0x6328c8156cefe93178,0x5208520069466]) (by decide+kernel)
def stopd8_53:=stops 40 [0x24157f2417616bf0ab,0x8fb19f111f7f01177f,0xa1f85dacf85dfc446,0x3e177f0a177f04bcbb,0xd17633e177f0e176f,0x16a5b65785a96d97ff,0xaf0b512d2fcb6e415e,0x5a57c812d2fc2d44b4,0x5bd458fe084b4bf902,0xb4d17e304b4bf12d38,0xb72cf445b85ac82bc4,0x115e16a3111de88b44,0xa27385a967a239c2d4,0x5e16a10288ef0b5445,0x2905f85a9c2bc2d5e1,0xde8a41a3bc62290778,0x452081]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 202 2611 [0x4dfb290c64a420dfb2,0x20cfd90adcdc4196a6,0xb948c1bf652282e52,0x5aa99b76c908dc948e,0x8fed62443725241e06,0xfeb29102d52e524977,0x48a5de32928b8d3bb0,0x526852605258294921,0x94014a4f0a4e0d9b8a,0x994980a528937293c2,0x4a522ed937ef52d54f,0x90b8cecd2924472e13,0xe3359f6f34dc611171,0xdf2e5cbf14a5309ddc,0x6fd908dcbbf1d937ed,0x1ca4005cf452a852a0,0x51df694826394a83bc,0xb0febdbc79737e1ca5,0x169e3f910dce39a6fa,0x8683c7295077932908,0xe0f1ca551de4e6e521,0xed51fc3faf3d63cb9b,0x781706c8b1fcdd9afc,0x221ce9ab17e5def702,0x228ef08beb2958cf45,0x3c717d652b19ea9ba5,0x148c7]) (by decide+kernel)
def stopd8_54:=stops 40 [0x905f829057ae4520ef,0x5e14320af5920af5e9,0xc6482be4142be40979,0x51a57af4c82be41a2b,0xbea46415f22a3caf91,0x40afa959057c8a932,0x508bf9070af7920af9,0x7d102346f8c4408df4,0x1be1128811be881103,0x37e2fa28408df440b8,0x22387ba2c85f9fa8fe,0x117e8846cbda971fd6,0x7e4de88bda991fc775,0xfb488bd5891fcda511,0x7445ebc4450f7c488b,14]
set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 162 2631 [0x7e5df4c5cdd105eeef,0xb00a294ae134c69ba1,0xc29682964745f13994,0x2970145f202ef17296,0x5296015d0629782974,0x600a5a0a5939297c74,0x5cadabf0a2fa9cc5ca,0xd653098f1ddef7e78e,0x30108298802780d3bb,0x94c263d374d9030ede,0x88fcca6336f187f5f3,0x26f18acf766abc531,0x1bdcd97679ca62009e,0xa640dfb334af947f04,0x525654a670a660a650,0xd978ccf25340e3bdbe,0xa92347e52582978c6e,0xe52690f1f94d014981,0x36e3faef579161e1dd,0x1ca5836ca6926f0e6f,0x34a691236afe1ca4e2,0x2b56bf293c]) (by decide+kernel)
def stopd8_55:=stops 40 [0x7488bffc88bd4570bf,0x1888fbbc88bdbc88bf,0x445ef6445fe6445de6,0xb2fc9447f9c12e5ff6,0xd4d8fe1421ae5bce11,0xb9298ff3ad17f53a3f,0x70d72dd7ac7f0d7285,0xd75eb2dea7c35cb70e,0x44fa0a942dea847f0,0x8374df0440374df1bf,0x6e9be0b806e9be1120,0x8ff54a3fd518ff0810,0x2fcd8c11775523fd53,0x8834fe58d045fd5582,0xc810697f48834bea40,0x8920d2f]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 174 2666 [0xcd33d436afcd50a4f7,0x5462a1d337d4368fc8,0xe6f8fe0d936a21fdb2,0xb765c8da8ed91a2b52,0x5056f777f91a864c5b,0xbbd150bf4079a8bbcd,0xda6fb1becaf50595a8,0x89a50ea03566c2fe02,0x2d5a30bfa143dae870,0x6aae3818ec22e743a8,0xf924a391b36ecec9c4,0x2faf9ba91a65ca336e,0xd32645742291f732fa,0xdb2af2cc538f91cd48,0x31b3070a85f248e0c8,0x24b6cd1c5f38cec076,0xf9e37499f3f2eb32f7,0x1e70fe7678f8d220f1,0x31815e43ca5cbe]) (by decide+kernel)
def stopd8_56:=stops 40 [0x22fe110697e41bc0bf,0xe9742fe902e87f855d,0xa917f48817f481103f,0x5696f50116f50117f0,0xe902287fd57822fc15,0x22fd63c117f4811c3f,0x2ea5f68042ea7f5588,0x8baf42fc2ac5d4bfd0,0x81ff085d4bf202ea5f,0xe113a0bfd040bfd008,0x5a0bfd1c0bfd00b81f,0x2fc754117e59a08bb8,0x11a3fc668047fac882,0x3822fc39c10499fba0,0x1a0824cf70e7045e87,0x6f8cc822fc155997e1,0x8b04126]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 352 2682 [0x18f8a5f7af774bf3b3,0x44329f83bf22ff02e3,0x2a0055e94fe00d2011,0x200c8152a0417fcf1b,0x4786541877180014a8,0xf7337469d2a1050999,0x385431f4a850ff1804,0xb2a24f32acbe544054,0xca8b0a8a36f98c041,0xfa18c06728e643282d,0xd95671e1951a15186d,0x853f1e3b01a4e5531,0x80a54605450541854,0x51c3d8142d9e76c58c,0x61502572de359951e1,0xc0a151a1516150a150,0x1524152215203d3458,0xcd9c3bfa8945a31526,0x54a1e742e539028867,0x8c0c052a0a54b054a8,0xa65400a8aa03151c6d,0x8ca970efde2a3c181c,0x24267cfb82c5ef6317,0x7ce03498d5171c0a02,0x7b8f8f9f1d4062a5cc,0x7f9b0b3b3c65e97f9,0xff36654c83049ce54c,0x7cc3e65c070854d12,0xe12995384303842a6c,0xa9d25cbe1f3dc60a00,0x39605792ff0c1633e4,0x3f8dbd54a9e0d95087,0xd74b02242a2008c187,0x4307b3953e33f0c1a3,0x65ee3071cb3f639540,0x2a6c2a60655672fe6e,0x9ac838142d9f254f9e,0xe4ee5500ae54e076bf,0xa74f72cfcbfbfa183c,0xde598c26535bfb9d32,0xc6142efc54f14f9b3b,0x3995165511c95420a6,0x141f792a84db8aaab5,0x2cf72a84361d5d66c3,0x54672ab33c18d8bf1b,0x1f6c570b37dbefd9d9,0xc98629059548396e1d,0x9b2c76cf2a88353f6a,0x5a3]) (by decide+kernel)
def stopd8_57:=stops 40 [0x5584996e1560824cf7,0xfc22424cbf201265f8,0x2acbf841265f849f02,0x5ac047b855f02fc224,0x19b045f855bc047b85,0xbe08bffc08bdfc08bf,0xc237a16e11a0ba1ee1,0xd205ff4e05f844f42f,0x846f02fc224234bf08,0x117f56a08bf8411a5f,0x1143dd6046823dcd04,0x11c3dde046823dc234,0x6e11a50b73411fc234,0xd345f8c08d2fc234e1,0x90440fe0b90440ff08,0x17a0881fe17208be0b,0xf42f4117c17a0881fc,0x1781103]
set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 327 2725 [0x19474fdd5462dde297,0xcdadc39dfbea3b862a,0xcef9dc2fdc7c7cfce1,0xecf477bcbb6d862b21,0xdd0fcf2fec39bc62db,0x5d8f9f2f239c41f3bd,0x89c4cb8a94fbc3161f,0x2c629b7a118b40a5c0,0x1c6c2859bf7f0c5e0b,0xfdc630029802281227,0x87679b614bfb328c8d,0xdf6e4618c4fbf2f72,0xcc08a82495891d7d30,0x44df465cd5c9ae5618,0x5148ec4a1e1f6fe7b9,0x7c3cfe3fb8c680aa9a,0xdf4567c31a8115991e,0x2f496c54a18d92dae4,0xae6d73b0c6c04581c4,0xd97e70e76294465dc2,0xafffd0e56ff8d8c703,0x787f4bc6e87b7e5c38,0x456dc2c3cbe47ce87c,0x2c676a8c720b5b07c8,0x645c652e46e1f1e38b,0xbde1cefdf718e817b7,0x7bd44dcb9b0e6aa1c5,0xfeabfdd2e8771bf6fe,0x15e24e8dffc32d8ba1,0xd3d1b2749d0f2e1cbf,0x3d0ffe718ec08b487c,0xd3d3640510cca3f486,0xcc0b7d159a422d094,0xcfeb99b081746b68a2,0x66f1022418f0e723ff,0x823fcb9c3a202e849b,0x48df488be40891502e,0x1532e]) (by decide+kernel)
def stopd8_58:=stops 40 [0x440fbbc08bdbc08bf,0xeadc117e22a08bb115,0xef5c0881bf081103b,0x3497611240af089044,0x448c0477ac9822fc11,0xd045bf6045ef6045f8,0xbc9b4116e4da08bf29,0x55c97f0b815f081703,0xf8408d1de321023bc1,0x422fe155e97f57708b,0x822fe11a2bc6422bd4,0x2fc80c7f203585f901,0xc2dc7f5816e5f820b7,0x90bf137045f84b822f,0xd602387bbc5808f705,0x3ea3f821f52f]
set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 298 2743 [0x2b3c36b5308c4e311b,0xd6a1fcacc25c7fc787,0xb44172b20d6ccad005,0xc63d022e0ad20ed1b2,0x160f9550165c1be8ac,0x56006fc46315981bc7,0xd105cacd0ac9025610,0xc2b4c0aea231809e0a,0x5a995a8239b190408b,0x82b28f158654a87e23,0xe569856b056a94f2b4,0x9c1aa948f2f8c8479d,0x65bd99e39451fa3e15,0xe5c5ec6e38d5c60d00,0x8eb61363f83f3bf6f1,0x5c09e2ad0c8c721121,0x8b7e6ad63fd173346c,0x4648029a02313ee323,0xb9bea8b18d452a6975,0x3c6491e8bc72b5ca8c,0xc7f1c6d4cad411f1d,0xa78c9478e162b582b6,0x8be3959863f85aa6d3,0x3d8fef15b273fcffa9,0xca07b1c5c9c6e464f,0x8a16cd178d9d5e367f,0x80f80cbe0aa8b4a980,0xf833811415b42bf6d,0x9f9f032b702b6cfa68,0xb7b95724445571e5f,0x801142dcd723738cc0,0x6b911fab715516680f,0x1f819841459a0d1dc5,0x1e65b59836a3dae360,0x4603f0afe7556d1f6d,0x9a03f1cd3571f6d826,0xe29fdfb66762f9294a,0x8d7130cc40b73d5407,0xba2ae7bab2b6cc6aad,0x8fbb233182cadc1e95,0x3329f7fb8cc81b08c]) (by decide+kernel)
def stopd8_59:=stops 40 [0xd045e9f08fe7c208bf,0xfc108d97a0846cbf5e,0xf8c7f3e3045f8ee822,0xc117e6863f823432fc,0xf5ef045e937822f49b,0x451fcd14117e6d208b,0x45f8788fe083c4bf3,0x8bf1c5045eda045eda,0x45ba5ebc0450f7c40,0x8117e50208bd0570bf,0x77986023ec111b97ae,0xf8822f4111c97f9811,0xfcd9c25cbf377045fa,0x23f84bac387b84be42,0x2e16e5fabd84b97eaf,0x604b97e1]
set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 203 1638 [0x3f7a7fdcb1fde1fdf7,0x7a0f1fefcc3c3d3c5f,0x7f95aaf5987c658ff7,0xd3d5169e4290b5485a,0x1e5f6fefec7f7f1a5c,0x9c7f72b78db965f766,0xeb046c2340aba0a941,0xdd90655d1f7964a603,0xdfde1c936298fae17,0xdcd952c126e328cabc,0xf602fbf2ca3ed95767,0x7f7fbc3926e53db471,0x23619872af4972b7cc,0xf12e4a703ec833894c,0x78ce40b65e95be2a56,0xc175fb91c395c07b93,0xdd1eff7253c1f6819c,0x1f957c00fc15c23dca,0x25441f6c19d44611c1,0x4a99f45674fa7ccb8b,0x80fc4bab8e9f764dc0,0x3f0a80fc15c41ae166,0x1f8e6dd49561555c0,0x8a80fc2bcae2095715,0xc99909d8095815e036,0x192b253147dc06db09,0x1d3860388283d]) (by decide+kernel)
def stopd8_60:=stops 40 [0x32fcd95617e12e60bf,0x919ef9048cbf36712,0xb7782465b9b28feb0e,0x1982fc609197e7048c,0xb2fd655f97a3a23f89,0x92b04bf584165eac20,0x2dcbf2551ff22be97f,0xe96f90c13e33213f90,0xac3585bac2812dd616,0x58a0bfccb0bbbcb0bf,0x1cbf11b1f52feb147f,0x776b2cbfac91fc46eb,0xf1fc7747d4bfacd1fc,0x4f4bfad31feb447fac,0x4bfad7b45fd6a8ff68,0x1683c]
set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 161 1756 [0xfba03cb5e6abc6e8c5,0xfa68befc6e4ad0f618,0xb8cdb01f8a603e1e3b,0x2803e057182fd2b902,0x25720280fc01143257,0xbcd307efbf7b62cd73,0xacfee2b98f07f5f372,0xf0bb603f00e55190dc,0xa15c40a680fc1b01f0,0x370a573856d02c595c,0x5c847eb65740280fc5,0x3f03ef036f0a92b61,0xf836f82dd2eada4ae0,0x1f801b88272574a63e,0x83719af14ae9095e05,0xdb4add1caaa4af83f0,0xae92ec57324b01ccdf,0x3096207e3318dcc47c,0x690ef7a7fddccabc96,0x15f6b8de4573ff0e53,0xca6e21e1f9b7534a0e,0x21c9362995782bcd]) (by decide+kernel)
def stopd8_61:=stops 40 [0xeb647fb460bf1968bf,0x60bf1838a5fbc1c52d,0xe2add2ff156d97e38a,0xf12fc95c7fc55be5f,0x785be2304f8cc44fe2,0x7778a17e50b74b7ae1,0xd4142fca11c96f98a1,0xd728ff5c63fa08942d,0xe17ef05a4bf78b165f,0x7e2d23f8b4dc2feb9e,0xee1a2bc65c2beba6e1,0xd5f31ff33c2eef3c2f,0xbf18f5f32f6bac63cb,0x5f71ffc2fa97fe0b04,0x14efc17be2bb4bd]
set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 144 1767 [0x857500e9b228fc8173,0x9ef898e0aeb118a033,0xe656f8a80f67dc7e50,0xef9a57685761e0feb,0x2bbc2308a7efd7e577,0x1c96407e606ee2bf87,0xf3837812e5957a4bba,0x7e806f125d7e4b283,0xcfb89680d0f9b34966,0x42bac37e25a4d65750,0xb82a0023b0d26382bb,0xb684b603f5037a0f71,0x7ee96e15514d54edc4,0x520fd6011c0dea0aad,0x95e0133412de03e990,0x4b5b87db679b4af121,0x37b84f5f95e42d811c,0x95e815e612e00a3f60,0x2325c41fb41be0975f,0x5795e87d262fd715e6,0xc0520af52d276c2768,0x1685840df443]) (by decide+kernel)
def stopd8_62:=stops 40 [0x12f54f7c17be2bbcbd,0xe17d4bdaf1f05ef82c,0xbd47faf31fd7dfc17b,0xc784f7cbfaf71e12fe,0xbfafd1febec7faf91f,0x932fff0e797f5fff8,0x23ffe345f8cfc5ffe,0x5f9409a2fc614097f6,0x3dd17eeac14bfb0374,0xd15ee9604bf08f1fc2,0xe17778e17ee8d15e31,0xd9bb9c2dce11c96f98,0x72ec3cd05cbe1960e5,0x32c24bf0f3205fe641,0xbf0f30ad2fc658597e,0x30804]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 148 2806 [0x1b65795bfcb7f6d2f2,0xde9dae3558754557b9,0x1e8edd563a195e8d34,0xe9b22e12dfcb738747,0xe12dfcb3d0d3159e40,0xc23f0a3f466843faf9,0x12011fb08d84b7e6c8,0x2378437e4c02f81508,0xe308caf619a9edc347,0x7900fc6d9b4d97100b,0xd8537e4d4c24118565,0x6fc9a9848447fc9308,0x6b1e7b8d08d3611b0a,0x638405f0c9db9826d,0xe5f737384867337c5e,0x93d364d0fea4f0f99b,0x6c2d824409dd217bba,0xe1f3a64e5f73536583,0x220cbfd46e0]) (by decide+kernel)
def stopd8_63:=stops 40 [0xf2fc658696e30804b7,0x31654bb196225f8cb0,0xbf5f92d32f8658997e,0xb152ff316997640b4c,0x7632c64bb1962e5f8c,0x44a5ede2252fc658d9,0x97f9af17798894bbbc,0x82065fde0ad2fef09b,0x2fc613d96e3040cb71,0xc40c77bc2065bde103,0x74bfbc4f65bde27b2f,0x902372f4811b97e32c,0xe97c302e4becc46e5d,0xde6205d8c1152ec605,0x73177984dcbb18b2e5,0xcc15a5de62392ed06]
set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 162 2818 [0x6ea5107d4df489a927,0xc1fd64fcc10935d3e7,0x701206a44e37e62f65,0x375a25f8a37e74c9d9,0xaeea40481addcdf08f,0x8d22b18dfb75b750fe,0x876519aff2b18522b1,0xe993992d46fa348a8d,0x3844bf149c919bb137,0x4220e713bd819b0e99,0xd8a1adecc531be7694,0x1dbad089e0cb831b62,0x9c1f36f29ed140c7db,0x69b822c531b089b629,0x639a8ab137da20cbf1,0xebd6ff022c23d185e0,0x47527feb530918fb08,0x3af52d692ad3342adc,0x1adff3632d4c24701d,3]) (by decide+kernel)
def stopd8_64:=stops 40 [0x12ec658f97e30744bf,0x59197e83226e5b8cb2,0xe15a4725b8c59b2fc6,0xffcbe1964e5f5928f,0x5d8cb292fc607e97e3,0x2f2f6cb462cbd19656,0x494917e48af4bf18bb,0xcbf141245f922bb2fc,0x20d12fc9c4917e4845,0x17a48af4bd205245f9,0x41245e922bb2f44949,0x2f49c4917a4845cbd1,0xd7ec7f205245e920d1,0xfc6e6cc4b75fb1b92d,0x694bf5a3505fa81f72,0xfa835f2fd40fe97ea1,0x19d505]
set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 276 1818 [0xed6e4c214c51fe0227,0xd01dcd43faf983a70c,0x4b4b0e19343facb110,0x961e16140bedd452c4,0x532c001fe41c70e76,0xdbc060350febe76962,0xfde58a058990f2c480,0x44162a0a58a01fa5b9,0x962e162c13f78e3c05,0xc3ef26e8263c2c603b,0x8c81f7849473963243,0xee58d003488f65cce5,0x1c7c67f784a878b1b0,0xc70962a309b0cb2640,0x3b930e079c7223e862,0xde4dd8e2c700a32674,0xb1d192c545b6785c6c,0xe126201c8cf9d824b0,0xc15c9910d9bcb1d1cc,0xc802c7c87963c7bc9b,0x12c84f7964007e1e72,0xee5920591839205910,0x84d964e164c7bcb250,0xf2ca00cb01a42c9cf7,0x2ca83ba3cb2901fbd3,0xac67bd97ef3639292f,0x6581dcd964237e6f2c,0x1ffc1ca067a396561,0xefbc7290de5960120b,0x65a165016441bf7dbd,0x2cac5767090000e541,0x2b005d1e87de6f2cb4,0x5c2bbf6f2cac7ff2c7,0x397965c27e031028bf,0x3ef71cc02cc0f165e4,0xec70f2cc0f7364a222,0xfc599003118e1e5989,0xcd42cd02ccc860310a,0x826f41cc42cc80a8c2,0x6e137c636737f852cd,0xf0e68166c1b0930716,0x2cdcb793123d]) (by decide+kernel)
def stopd8_65:=stops 7 [0x2fd41a597ea0fe4bf,0x97fd9504bfb331fd41,0xb351ffb2a1]
set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 43 2495 [0xc6fe3659c04b66f57e,0xb381ad7b9e8a6163f8,0x420b9676167478b390,0x2e568967bccd849a14,0xad0ec59e81a218b3c0,0x3f1dfb8ef6dc]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0 ++ stopd8_1) ++ (stopd8_2 ++ stopd8_3)) ++ ((stopd8_4 ++ stopd8_5) ++ (stopd8_6 ++ stopd8_7))) ++ (((stopd8_8 ++ stopd8_9) ++ (stopd8_10 ++ stopd8_11)) ++ ((stopd8_12 ++ stopd8_13) ++ (stopd8_14 ++ stopd8_15)))) ++ ((((stopd8_16 ++ stopd8_17) ++ (stopd8_18 ++ stopd8_19)) ++ ((stopd8_20 ++ stopd8_21) ++ (stopd8_22 ++ stopd8_23))) ++ (((stopd8_24 ++ stopd8_25) ++ (stopd8_26 ++ stopd8_27)) ++ ((stopd8_28 ++ stopd8_29) ++ (stopd8_30 ++ (stopd8_31 ++ stopd8_32)))))) ++ (((((stopd8_33 ++ stopd8_34) ++ (stopd8_35 ++ stopd8_36)) ++ ((stopd8_37 ++ stopd8_38) ++ (stopd8_39 ++ stopd8_40))) ++ (((stopd8_41 ++ stopd8_42) ++ (stopd8_43 ++ stopd8_44)) ++ ((stopd8_45 ++ stopd8_46) ++ (stopd8_47 ++ stopd8_48)))) ++ ((((stopd8_49 ++ stopd8_50) ++ (stopd8_51 ++ stopd8_52)) ++ ((stopd8_53 ++ stopd8_54) ++ (stopd8_55 ++ stopd8_56))) ++ (((stopd8_57 ++ stopd8_58) ++ (stopd8_59 ++ stopd8_60)) ++ ((stopd8_61 ++ stopd8_62) ++ (stopd8_63 ++ (stopd8_64 ++ stopd8_65)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 stopl8_1) (LevelN_append stopl8_2 stopl8_3)) (LevelN_append (LevelN_append stopl8_4 stopl8_5) (LevelN_append stopl8_6 stopl8_7))) (LevelN_append (LevelN_append (LevelN_append stopl8_8 stopl8_9) (LevelN_append stopl8_10 stopl8_11)) (LevelN_append (LevelN_append stopl8_12 stopl8_13) (LevelN_append stopl8_14 stopl8_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_16 stopl8_17) (LevelN_append stopl8_18 stopl8_19)) (LevelN_append (LevelN_append stopl8_20 stopl8_21) (LevelN_append stopl8_22 stopl8_23))) (LevelN_append (LevelN_append (LevelN_append stopl8_24 stopl8_25) (LevelN_append stopl8_26 stopl8_27)) (LevelN_append (LevelN_append stopl8_28 stopl8_29) (LevelN_append stopl8_30 (LevelN_append stopl8_31 stopl8_32)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_33 stopl8_34) (LevelN_append stopl8_35 stopl8_36)) (LevelN_append (LevelN_append stopl8_37 stopl8_38) (LevelN_append stopl8_39 stopl8_40))) (LevelN_append (LevelN_append (LevelN_append stopl8_41 stopl8_42) (LevelN_append stopl8_43 stopl8_44)) (LevelN_append (LevelN_append stopl8_45 stopl8_46) (LevelN_append stopl8_47 stopl8_48)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_49 stopl8_50) (LevelN_append stopl8_51 stopl8_52)) (LevelN_append (LevelN_append stopl8_53 stopl8_54) (LevelN_append stopl8_55 stopl8_56))) (LevelN_append (LevelN_append (LevelN_append stopl8_57 stopl8_58) (LevelN_append stopl8_59 stopl8_60)) (LevelN_append (LevelN_append stopl8_61 stopl8_62) (LevelN_append stopl8_63 (LevelN_append stopl8_64 stopl8_65)))))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:2607=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 280 280 2607 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=2607) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x8fe3663fb41fc28c7b,0x5f80105d72105f062,0x5e88085fa4105f961,0x45e88045fce105fa21,0xbf1050bf0a1105f880,0xe30417e20e17e17e20,0xe20d17e20c17ec0417,0xe93917fc8717e5b917,0xfc8117f3b917fc8217,0x5fd9c8ff66e3f8db8f,0xc84bcbf0a1e45face4,0xff917ef3917fc8a17f,0x45ff2385ff21792fc2,0x30e45f8ce]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 532 280 [0x1307b5c94a5294b8b5,0xc9a3e9d294a53ca559,0x4a528ffba725656b9e,0x14da4e67f6ac93fa72,0x7514fc93f74e492659,0xa9f54a5df6494a5296,0x94a5294a52e4ada229,0x47787df9736d1a1492,0x4af47d7a4a59494a4f,0x9349971344d52da291,0x529f852c9bf68f4a7e,0xcb6adba550c9e1afbe,0x6ad52964d247a3a575,0xe4c9b9fa7afb4fe655,0x6e7ea68abd4bf3d127,0x9326fdcbd28f4b997a,0x1ccf6dd5f7ca51fef8,0x59ff33e93fab58f7aa,0xfa594ffa262859ea5f,0x76b357294a459a4c59,0xff744948b6f46c327f,0x93f258b7aa744ec348,0x9a64d6fea24fdd37b4,0x9cf1734cd5adbc950c,0x797744ead52fff452c,0xd6906ce247cded247a,0xf53366ad52b871fa70,0x208c4230bc93f276c5,0xfd4a0555ab75d28bbd,0x4a296530a4bd277541,0x7ef1e89324fa912a3d,0xff2af948f22585f47a,0x5bea67d62d5aa2bf49,0x5c9fcbd7ed3ca7ebaa,0xbdcccbc93afa7e8f26,0x44c8268647b292daf8,0xd4f75f0e99e555faf1,0x92afa3d1e5299533a7,0x5906df490697d5f17b,0xc4a5c9a5d60acd59e9,0xea9ffc4e528a7acaa5,0xd9324ed51a45e75462,0x8eaae4a9bd236cabcb,0xabcb32649daa597b25,0x6351cff92477ad136c,0x494a559130765566f5,0x375a8136ab64add6ea,0xcab6f3ab8565eaba91,0xccfbd179d5ca96a97a,0xeab6f3ab852b6e24f5,0x7bd179d5caea431649,0x2f2059eb46de8b8b9e,0xe42db5e61ec4cd53e6,0x4f25a91c22fea40332,0x4c9390d6d4efd1]) (by decide+kernel)
def stopd9_1:=stops 40 [0xc31c7be468bfe460bf,0xbe1291fca0c7f0851f,0xbf4940bf2d40bf5540,0xbf9d40bf4540bd0940,0xe14340bf0540bd0540,0x81c2fc2fe817f40a17,0x8182fd8502fc6502fe,0xeee07f1531de81a2fe,0x2a2e86047f2d51fdc0,0x2a2fd50e2fcb2a2fc0,0x22fe72a2fd5042fd2,0xe5f850aa2fd62a2fd5,0xbf78a8bf5450bf5425,0x17ea8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 560 471 [0x428d523f6be4233b52,0x485530abe4233b5286,0xfab9294a529716b4ff,0xb4e494a5591324a520,0x5aed53b698641f8bab,0x61e9175769d6c95ed9,0x24c3d2ea499346d712,0xa9ba66742a52ed4b96,0x93d2bc3f6948d3af29,0x4aa4cb88624a9eea66,0x22b47295537a7b270f,0x50fa646d9556960ff5,0x1a5f4946c907eb5b72,0x543df52554e1b3f87a,0xfd2e65eab9fea7298,0x2b1d8d43b20cfe99ab,0xab22d0fd48e51da569,0x24d9ff241fa3cc4db2,0xe8d94787c47e22c853,0xa522d93624b4ca95e7,0x1fb9d869944987a794,0x287907eecb2c754f44,0xc30fdfd4fa287b9db6,0x79a8525cee33c54d6d,0xfeaf13107e9e49d0f7,0xbea1f0e3f8b5529c41,0x9956a742f46e78db62,0x3a2a7cd6d2fa794512,0x87cc597a4fa9744f52,0xd57d146a87d5a17c3f,0x97aae8c9e51507e8e1,0xaf8bdc49761e1f932e,0x1f9a53d9950edd3acd,0x9743f0ffe3af4f4ba9,0x9a9b5f6e54beaf8bdc,0x7587bd2f49ea985ad3,0xa5591307b4b54a529b,0x294bb625aa5294a53c,0xb656ba1eb0c9ea94a5,0x4abd53f49e943fb257,0xa52d124fd9138895ae,0x5294a52949da5b5ad3,0x628ef0fbf73cab454a,0x7eeb4548d929679234,0x4af4a52528dd5bd253,0x592719a4719a545aa3,0x1fdf2414b26cbe92b2,0x5729ab6c9b9a9555aa,0x7532ac5259349edc4f,0xb3238c9649c8291567,0x43fde7fc97a224c9b1,0x2d295b7ac77f542ae5,0x9270ac9af5e24a9257,0x52f59494bab6e193b7,0x3d3ad15c94d45cd2ab,0x5b70c9d6ab49d37b49,0x5fdbc938527aa29969,0x62ad28b24f54d35afb,0x955173]) (by decide+kernel)
def stopd9_2:=stops 40 [0x1517ea8e17ea85e4bf,0x8d17ea8c17ec1517e3,0xaa97602b174003174a,0x2ec00a2ec0202ec00,0x82ec00e2ec0462ecb0,0x5d800cf2ed2002ec05,0x5dce005d80445d8008,0x21cbb0008bb001ba,0x362ec01e2ec0041976,0x2ec0602ec04a2ec0,0xbb0025e5d850802ed6,0x617e00bb7800bb0050,0x6002ec01c2ec00bc97,0x1a2ec0182ed8002ec,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 840 687 [0xb5529bda4ae9d68ae2,0x62b29975477871fdca,0x9745cceab75ae85ef7,0x9aa454a2b9eab28a96,0xa273aadd6ba17d977d,0x528a67d565152c5cc7,0x712b4b24ed7ed26291,0x69b44ea561ae350f5f,0x8991da4f4b6bcc68ae,0x15ed56b1572afaafb8,0xb93ada54ea29750595,0xb5d4e5a925294a5294,0x226eb758719294a529,0xa7639b54a5954b52bb,0xd59664dda524d36ba5,0xeb4e94a5294a53caea,0x9294a5d24dd9137103,0x2eb4f2eb9b49166cd8,0xa6ec89a53296a94a5d,0x94a5d4dd913b4a9f54,0xc18aec8995b4fab892,0x9294a5294f32eaa072,0x32bba519d696b9ebec,0x6266333d2c96493291,0x6a6d5529eeb4fba880,0xec929b49da92534db1,0xc8397dd15d9375a9d6,0x93893b2889d396a4f6,0xce268158937649e536,0x9552ae1444b3d938c4,0xe19624a5294a5294a5,0xb3d8924dd6a75275be,0x92c9265bb3352e8896,0x69ca662e9aed006889,0xb518ed4fae1446b03d,0x375a5a934da4e4ea49,0xe5a933641ca57b5d91,0x7a24da4e24940c5774,0xb470d1cb67fc924993,0x18b562f1999a2d768b,0xcb59a88762558a3629,0x294a529674d2a9d59a,0xc14a928dc95d4dab89,0xa494a6ec89ec52d40a,0xda9418aec89f254f6e,0x54a525e97d4aad54cf,0x6231a2c9e48ef6955b,0xaf5442b132c53316cc,0x6b8899fa7d546a9572,0x13d49294a4995d96a5,0xc46401a666d4aedd69,0xe655fa24d8a762d18,0x792411a6a6d49295b4,0x4d315cc5db196c7232,0x5ae2bb6954eb35120c,0xef54a6ecad6a44cb51,0x8d90f69d5b5226eb4a,0x9862898b6630d8d363,0x8303ab4ce490add40c,0xfab35c289970dc94a8,0xc6624e8ed1ea5945ab,0x3f36abed3e32537769,0xad8945c933a9997bad,0x8c5764cb5275d913d4,0x7269f5b53548a072ac,0x1e6df59666668462bb,0x689da71b1e4ccb3e4d,0x3f12b4a2a154aacd5f,0x4b7252a40c0eb43389,0xf68b59b576403146c6,0x9bb58da44ccd24a594,0x606ceb4fcdab63516c,0x996a569279bb20d8f9,0x4c0e55cdad2265a938,0x695671134d3eb6dd91,0xc81b73d2f6e3d97566,0x552add5d918c58b1ea,0xd4b30bd27a93531a73,0x191c6d52364c189aec,0x9231d8d963998f6641,0xfd108c483180c53327,0x139a83494c6a9f562a,0x93bba897a394a28ad7,0x4ad938626bf353cc2f,0x731fcc86303491b5a7,0x893cdd92ac67b1c2c7,0xddea569389ea9af582,0x8667b5336bfb933ad4,0x41991464b193365019,0x8c463398d763a58f66,0xd2530ab959689c6275,0xa9d95fdd19d6a49ea4,0xab25ac9a3282cc3b3d,0x28c6c31d4c7bb20ec8,0x65290d4dabb59ab7d1,23]) (by decide+kernel)
def stopd9_3:=stops 40 [0x8fe1ee3db21fc9cc7f,0x716e58316e1663f8a4,0x317e18217e90317e18,0xa16eb0316e18117f38,0x317e18e16ef0316e18,0xd17e18c17ec0317e30,0x6c17e2da3f9038fe18,0x20a19e5fa41052fc41,0xa5f882a22fc414217e,0x2822fc414374bf9c20,0x20a5fad58feb523f88,0xfc414c17ec0414bf18,0xd8708fe3c63f8829a2,0x6d63f9758fe2be3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 526 1041 [0xd2967592b227683eae,0x24e571b925644f5b7e,0x4d3a5294badd49294b,0xfd392b2b71ecf8399a,0x4a24d39253ca71e0ec,0xd392499644bdfe783a,0x7df2e79249e9e7dfe7,0x29b7572529621ad24a,0x93563d951252c7b03f,0x27a526dae57b28c628,0xf2b499716fed8f9349,0xc2a193e0d9e53df244,0x2529c7b3adc1b21afa,0xd65c9691893d13e151,0xe237b9627daa24e3ca,0x9e7fca71fe25456932,0x1a654ae1563f7cd369,0xf2548a85c3b5cddf33,0xd58fd6f539294f7cc4,0x6b448d18a349af6076,0x758fc744e201a8b493,0x94e4d44ad1ca65b467,0xae8d26d581c9f3eb5c,0xa72406b2d4da5913d4,0x48a97d32dd313ea569,0x5f6362ad55d285e921,0x4f02b9ea4de345abb4,0xfa97dec5296d13d734,0xf78dc7e24ead265c44,0xeb1f9eb7d79a17f1e4,0x3b8753bb82c52689f6,0x71fcf95563ded2bc4a,0x3af93f1f6b2e27eb6a,0x7baeb9d7dad7c5eeb5,0xaf8f5e71189f7ea193,0x2793a2f4b69dd3d815,0xa95f17bad2c792bf8f,0x2b4ea9f4adeecae95f,0x2468ed41a579141fae,0x6a94da95644dda93f6,0xf76a94a529d4959137,0xdb9ebb9b7574398f2a,0x5994327aee6dd623cb,0xebb5b5cce2377fb31e,0x23312950ecf92717dd,0xb0f9276aacb1cbeef6,0x5eabc93b5257694557,0xadd76266be913b4e3f,0x89dada49e72262b573,0xa6de89aad5df1375ab,0x5294ab22769252ac89,0x1442d3a5294dbad392,0xb4e4ad3696dc301c03,0x1135895a5f48e510]) (by decide+kernel)
def stopd9_4:=stops 40 [0x900bf4900bf1d00b7,0x5900b70500bf9d00bf,0x6100bf1900bf7900b7,0xc50c7f8068bf8060bf,0xbf4031fd6c47f0e31f,0xf5833cbf4958bfb158,0xf3ab17e8ab17f58217,0x6562feb022feb06e97,0xb1a2feb182fd8562fc,0xf16f1ece547f5b31fe,0xe267a8be18d1fd0147,0x665f899842fcb09997,0xc4cca17e26608bf9c2,0x26670bf0bf1332f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 464 1242 [0xc02602f862929b492e,0x96d17d24bb9b8bd201,0x2bb3756b899ca4b4be,0x7abeea299530a24dae,0x1efae2db92a3158f76,0xaa9c95be8c3f32e038,0x75a51fb0c852940380,0xfdd890aace52ba77d2,0x3494b29b50bed25b38,0xd0beeb75e64528f511,0x1c02b5a9134b4b69b,0x5f75a5afab276b6a79,0x22946289a9a634eeb,0x4d4d31a774afbad01c,0x64680a425294bb5314,0x2b226eb754a7525692,0xdf896a94b297474da9,0x468b5713dd495ed93a,0x6e24ea44de9c5c02c0,0x2148691525ebdc90c7,0xe2b5cf6cabe4a6226e,0xed25ee4a6e515336ea,0xd864f94b4f64f49934,0xd5539294bd664d6a8f,0x51166497b6ca4ced4e,0x56b99b3f6556256e59,0x921446aba24b39559c,0xa959eac74d5cb2a674,0x8fc5e97ae45c3cb4c6,0x72d321a270bd2d2dae,0x96d3add49d730c9f58,0x9dd5f5fb2d313b1e96,0x32a2564e76b69279f8,0x64e275af872f313d55,0x257fb2fb63d5d33a22,0xfdb2f6ee4af526eb75,0x2d597ae2e495ea4dd6,0x257ada0e4e4a52926e,0xb690a2dba74c37a76e,0xbbeaddef34e4f5db76,0xbbef2ac9d3ea494a5e,0x5a2f46ab5275a5689e,0x494bb52e6237652899,0x242a1eecc533cfd53d,0x4b7aaded8b68e3dc72,0x275455da5abe36932f,0xc06b2d314b76a79675,0x6722a]) (by decide+kernel)
def stopd9_5:=stops 40 [0xa2fc4ccc17e304ccbf,0x18318bf0c12c5f8608,0x5c47f5b91fc304717e,0x4bf9c1825f860a22fc,0x1923f860822fc30437,0x305e17e4ea3b8648ee,0xc3045e4bf0bf0c12fc,0x9f68fe29e3f8609c2f,0xfe6da3f9048f6b7e3f,0x383ecbf2c1f65f9428,0xbf0bf0fb2fc107d97f,0xfe4563f8748fe703ec,0x87585297c3ce3f9168,0x317e58294bf1414a5f,0xb014a5f8528e2fc296]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 460 1351 [0x9a937a2a99aab17932,0x3be28aa82b264b62af,0xd70ac60ac40ac20ac0,0xe02b3029bc56505642,0x24fe28ad077e2b3802,0xad800b80ad60ad40ad,0xde0adc0ada39bf17e8,0x8ac9badd6de2b8168a,0x13b5c2eac9a2b902b8,0x45760575158ae80ae6,0xc15e815e415e015dcd,0x7d1de293d5d15f015e,0x57f018aee3315f8e45,0x198af00aac58105800,0x61470b081dc5830582,0x8aaf5161c161801701,0x62c662c502c482c41a,0xa02c618e02e18c5a71,0xbc158c662c702c682b,0xe0c57a057905723915,0x18c59121c590058f29,0x82b31c8b263b5562c9,0xa0ac58f05820d262b5,0x165c76a2cb02ca82c,0xb120b060afe13166,0x8009eb68b340b320b2,0x7e2b8591058a058405,0x7407680b80b380b365,0x400b3e0b3c0af67d16,0x70ba8b420b2a00b80b,0xd194e02e1cfb45a235,0x91590e78a2d211ff22,0x5c05961c03008c57c1,0x402b284f5fa2d280c0,0x4e722d302b802b602b,0xb240b020ae80b500b,0x5a5059d05aa2d70b52,0xf6c8b582bb45ab09b8,0x35645ae05ad159375b,0x5b205b105b009b85af,0x6d427c8b6803b85b30,0x9d38b700b6e2b16d81,0xac05bb05ba01b85b90,0x97716f816f4b45bc05,0x4fbdf8b7e7203082d7,0xb800b6a7dbb16c016e,0xc405c305c205c11970,0x6253c5ae05ab05ac05,0x8b8a0b780b6c43dd8b,0x5b2318317cb2a9bfa,0x2e402e39c8b8c38061,0x8b7c7d16e016cce7da,0x2e482eae8fc0611da,0xb9a0b9807e2e582e5,0xd70ba20ba00b9e0b9c,0xa0ac5d305d2390fe9e,0x2ec02eb82eb02ea82e,0x3dd6818e6a2ed02ec8,0xe05dd05dc05db15d3a,0x8e1780177c64dd45d,0x9a8bc42ba7c783f22f,0x501c5e43e9b8f862f1,0xa417a0179cd45e605e,0xd46b4e4ed77d175417,0xee05ed05ec1e8bd60b,0xd77de49aba7d45ef05,0xea0de2ea2f88e8be03,0xbe80be67d17c8864c5,0x2ee02e4828bec0bea0,0x3ea2fc02fb9a8bc65a,0xb0dbfd45f90570b945,0x17ec17acb7bad17e8f,0x5cb35a75b]) (by decide+kernel)
def stopd9_6:=stops 40 [0x52fd105297e14a10bf,0x94117e14a1ba5fce0a,0xbf0a5285fac0a52fc2,0xf25f85f85297ef0294,0xc0a52fc294e17e14a2,0xc51fd70c7f0a5305f8,0xc6ec7f3711fc4747b5,0x10bf481d65f960eb2f,0xa10eb2fc3ac117e1d6,0x2fc3ace17e1d650bf0,0xca28bf0eb345f8c0eb,0x5f872c62fc394b17e1,0x95217e1cb60bf0e51c,0xe1ca10bf0e50cf2fc3,0x3e84f8fe23e3e88f8f,0x395617e13e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 458 1484 [0x8bf872e8bba729a77b,0x5fd2193d45ec158a5a,0xf9d69c5fe15ea5b6cc,0x2d3ea300830002ff8c,0x17541810180c180866,0x2b1790871778e53f45,0xfd828be80be0638bda,0xecfd3eb6b855b7bb62,0xbca5ac8bac7230294,0x3fb6ea3030e1498bea,0xd38c105ba8bae0c0e1,0x3070c160c140c1273a,0xc1c5a3069cf169f518,0x82fb02f316b22ec1c8,0xe8bdc0bd5ea2ef82ec,0x6f9183ca7d49c3a7d5,0x30802f78ac5e005da1,0x5eddf55630884dd6ea,0x99ceaac61209badfb6,0x6151c30a1ab2f5c30,0x619061806172ec616,0x38c3a3861c061b061a,0x61f1e9dbb5b461e098,0x623062229c62106200,0xd393dbd61bb5b46110,0x189418907ae860f7bc,0xa818a418a0189c1898,0x8c567202c030a17718,0x624098c2a33f4587df,0xe0c5c0c5a32ed462c0,0x883180cab2f8c220c5,0x25061f098c2c3df231,0xcc67aec8c2e3190f46,0x6879e8c6053655bb18,0xe30b97630983081c8c,0x8162f8031318e31010,0x6270980b00c306318c,0x700b00c6c33a8c6a38,0x10c980d40c320c6e3d,0x5835700b06db3e314,0x8fc621061a1c31c0f4,0xd8c360bd972dfde7c3,0xa31814fef318a4d49d,0x1c15f70c726ac93dde,0xf6c547f4231504eec6,0x1e831e031d9c8c741b,0x18fc15df18f8b5c3,0xa7e75d46422d190419,0xd6f16d19141910190c,0x1924b4648064706461,0x68326032583250adbf,0xa20ca00c9e0a327032,0x8caa0ca80ca60ca40c,0xddea4c7f195c195857,0xd832d032c832c1af22,0xbc7232e832e14ef632,0x8cc40cc20cc00cbe0c,0xc7e5d8cc61375b77a,0x77ab268cbc0c9e0c8e,0x403338333033283321,0xc2ea33583350334833,0xdc0cda13197019b0b5,0x1910190018f0d558c,0x964194419401930192,0x519c019bc1980197c1,0x506740673067206713,0x92ec67806770676067,0x2b867c067b067a067,0xd19f819f45633c8334,2]) (by decide+kernel)
def stopd9_7:=stops 40 [0xf0e512f2fc394284bf,0xe1f23b87c8fe1ca50b,0x3fae98fe80e3f96b8e,0xd8fe8163f9178f6baa,0x7e908d4bf2c46a5fd9,0xd4bf0a12352fc211a9,0x98fe6e63f8a28fe508,0xb517e2b517e3d23f8b,0x3517fa8717faa317e5,0x42ff506797e93517f6,0xa2ff5022fd16a2ff50,0xfd425e5f850ea2fd66,0xfd470bf79a8bfd450b,0x1438b7d468bf19a8b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 470 1663 [0x4b576a5692c48516a2,0x9fb792a767ed7898a1,0x4ed4a22528cd331e89,0x22777f5951b06a2d72,0x52fa694f292ed4a2f1,0x9a614d69ed6b6a6ed4,0x103e615439b577adda,0x37644edbb275aed585,0xa5c5ab257644dd6fdb,0x9d24eefe97240ee4dd,0x6636baef2240dd0eee,0x5259712455e4e624eb,0x975b51d49dc7a24688,0x2eab6ed76de371dbda,0x30fa74934dae4c3c92,0xa953a7e44dd6ea494f,0x9e44c1f927127e4c9b,0x143d492927a4d2d69c,0x7a50cb5a727b76b8a5,0x3d88bbe2ea4ea56d29,0x96a66bdf14bc94a559,0xbd175277dffb7787df,0x53a90aefbeff30e7f4,0x498ba93a8c8b537eeb,0x4d252bdcd13d4ab7be,0xfaa7df27b169cb5354,0x9e97be2b7a4bd8b774,0x4f454344d5d73029ec,0x778b06b5a7e5d172a6,0xd8cd22497b774faa2a,0x3d78d3f7fc29734e09,0x76350ee6b989516999,0xe24e853f576ca326ac,0xc3276ea4e1538d628f,0xd396befc5a27a956cf,0xdca59ff7c5a7d49c5c,0xb30c9bca665533e4f5,0x27befcbedbdf7d556d,0x3ef93da7d7ed7f6b85,0x293de4a9f9eea7f7c6,0xafacc38fdfd3336b9e,0x9a9b4551f8ab47efad,0xf56d53b6a1793d5fd4,0x2a7d7df75dea66b9a7,0xa26febec9a9b4ef7f9,0x9729b5c312148d6d36,0x94fd]) (by decide+kernel)
def stopd9_8:=stops 40 [0x1325f9188a2fd0347f,0x628bf3751fc2647f14,0xb0a2df60fe2b617e7e,0x10a2f45042fd20a2fc,0x5022f45022fe70a2fd,0xe0a2dc5142dd60a2dc,0x80a2fc60a2fc51c2dd,0xb582fc51a2fc5182fd,0x85f960cf2fd2162fc,0xba5fce2c5f96445f96,0x31fc77c7f2c08bf2c1,0x60bf6058bf1858bf18,0x4d1fc49c7f2c68bf2c,0x1d18b71]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 715 1795 [0xc1df07db24ab02b007,0xbe6f24daef97240c0a,0xbe0e46ffa50ed277db,0x1581377f54a5225c93,0x3be17e80561c92b270,0x3bff73ab6d23686dab,0xbf7aa76d2e02b04ed9,0x1bc1c8de902d049375,0x8deef95a40549c8168,0xbbfe3545693bec0a90,0xa449226f3548a81f94,0x3b80b43ed591bcb524,0xbf802d0e4924c8dd14,0xab5d1f2c6f5019d160,0xbc9205a0f137a5d0fa,0x64efb7ff6494a53691,0x9bd2936d714455ff10,0xfd2b4997143fb01744,0x6bec377c0c93ef9237,0x90defe80a32d24a526,0xbede46f4a59237ec0a,0x4bbe56b2e4fd815211,0xfc5e8ad265c46fdbff,0x1be7d6380fe7df2977,0x25e91568a16aaa1dc5,0x2530e42c0a909294a5,0xc1b428c17f805499f9,0xc2b9d00fe79a2b58de,0xdae24a61ca9d5fad15,0x8a94d2fa77d2771e89,0xa82726d24da0ef1314,0xe994866419df0c1001,0x9a54eab958eb357aa2,0x752bb5c9c89da4f4ba,0x7e8dec29b543a3481f,0x60a00d638936927a2,0x662258c2637b30d153,0x6b4eea4569ae95fa88,0x60c01320bf9a49d24a,0x41b988df5df86e9138,0x862069e40910926026,0x2b557de95cddf20188,0xefc9a492ac4f5683f7,0x9971240990d52ba794,0x2ef9bee2428a519ab4,0x9bf9f4b0c1c017417c,0x4d6f26d95c05d36e4e,0xcaf768ee9e4de40311,0x94ba6f715a9e64d13a,0x3dd7fc04c8eb5ffa7,0xdb5effc6f0ddfd7861,0x218926264db3bf6f28,0x8aa7d5da28db1d3ff2,0x1d680ba172975df3b4,0xb0c2401747aaf84099,0xf288666fca56365bec,0xaa775328252b65add5,0x420d016b08de5e8e52,0xdbfdb4f79017c0c281,0x405809efc05f29c3ef,0xcf25f7bf2b485fa906,0xc86160a4dc5680e20a,0xcbbf2b4852640648f7,0x50c3067e8146730e50,0x184fdc5202c44c3dbc,0x841c02d873dfa3ab02,0xfd01fcff4cfee18682,0x1405faad38e5f7dba3,0x2caf7f0f5e7776b43,0x918652bbf701607369,0x35a18a8292b2b4a3b7,0xc0589cda4132baf3bc,0x44c636944e311fa569,0xf7860c580a28a60b68,0x491b5204884137228b,0xef4c18b814588e0b70,0x927bfb790cc429722f,0x30460b7856ab214936,0xe46b3dd7f8360c600a,0xa34a60b8056f7e8aad,0x7e46b3d57f8360c640,0xff6db9fe1ea418d96b,0x1c2d24ab4da44e7fb4,0xaed415becdac5a9dc3,0x52eb4a264937890c52,0x94a]) (by decide+kernel)
def stopd9_9:=stops 40 [0x9d18bf0918bf4918bf,0x7918b75918b70518bf,0x8c60bf6118bf1918bf,0xee8e2fc4f47f8c68bf,0x931fc3547f0d51c5fa,0x1fc22c717ebbe38bf0,0xcbf4838bfb038bf08b,0x7a88717e10717e3833,0xc706e97f38717e8871,0xc60e2fc10e2f410e2f,0xc71a2fc7182fd80e2f,0x1c7fb050e5fa1ad82f,0x251fec042bec042fca,0x2c09597f67b60bf2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 679 1866 [0xe607e507d90a7f017c,0x47dd1e3f47e807e707,0x75c07ea2d1fa41d84b,0x7d8158fa263fdc0a90,0x2f3ffbe8fbe0fd66dc,0xe1d68fda0fd87dc3f3,0x7ef0321051f689fc7e,0x7f02d1fb0fb0c7dd0,0x5563e903f90eb47f1,0x9f47e607df07f30322,0x409905e3fa03f803f6,0x8e8646731f4c1fd4e,0x2f8fe05a3fb83fb03f,0x48047f8391f549fcde,0xff44fe3f103fc8e86,0x63ff03fe83fe168ff6,0xdfafbd2000b47ff1d5,0xe707e303253c3eb04c,0xabef48022d9fc80107,0x38160387e4032602ef,0xbf347dd08031581a60,0xb640304029b640210d,0x6f202046403806980e,0x516f20249d40e0339,0x6bf5832800d335fa4,0x754dede7b56dc36fe7,0xa101843202c6fc7de2,0x701a6101e101c6d901,0x2d90222bdb2040b5bf,0x2f02048260e0588e7,0xc5bc81408130d1f7c,0x96f02f07102c102a01,0xfc8183e83da051840b,0x8192d028c9b40ecf6,0x805e1aa3206c6fc81a,0xea833b8d37b5f8c194,0xe03f0136a6f6f3d6ad,0x81f081e2de40e840,0x990421020380bc082,0x5bc82400bc08230822,0x98b781921d8f5e104a,0x67005f16c8271bf20,0x190261b6b8d202ce4,0x22bf9019c0ca81481c,0x6dacb8829299050019,0xb0147a82de41584150,0x905c3241696f6fed20,0x8377be6d86df9365c6,0xa06901837e4e1f2064,0x482f0067052074fa40,0xc8b7fd20c486e20c0b,0x3240cac0a3806d420,0x6a2d90685320cc6ff9,0x46106e1d8f72106c10,0xf841d041c841c0df81,0x83b2de41984141f603,0x207641f041e88c83c0,0x28c0cb016de406840,0x10821042100b483f39,0x901fc20f020ec210c2,0x7f7967908a5bc8441,0xcf0cb416d7103c5bcd,0x2efacf01fcb7a33bf2,0xd81460f6837e42316b,0x3ab021836de4238df9,0xe40286f203f9f767cc,0x80207c56043040718,0x86dc42496909033c52,0x6d817c909437e8e418,0xf32807f032e050a3c0,0xd020b820a43641390,0x407f19f6f20f020ec2,0xf0eaed212c168d9473,0x7080600a926500bc67,0x2102e5bc80f0809080,0xfe109a10981034103,0xa210a0109e109c438,0x61078107610a610a41,0x6d85cdcd7db065e014,0x5421c07f3a55bd4f67,0x441b938be990aa5bc8,0x806cd3701324ba2702,0xfa40a8df902043215,0x60cd402440a4027209,0x27d868c5215c9b5afa,0x42160e47e125d13812,0x16402442150211020c,0xe58be8edfdbd921682,0xd8cb9bf37caa5767ed,0xaf960cd80a44479642,0x41de552b90b80ae9b1,0xba736f20d46ffe8fc,0xb88602d6790be10bc1,0x31843102b88612dedf,0xfafa30244659e43204,0xdbf37c9ad7b3c6ef75,0xd7c3066e33c29211db,0x1b041503f1926a1cd6,0xc219815c4328dfb7e4,0xb6f65abf4c09119019,0x94c8161df914ae0338,0x60ce0019c0a4c96412,0xa108a0fc848a9a9af7,0x34c07b5dcdaeb790a,0xe90d0436ff9710ce2b,0x264c86b01c86a08693,0x3e8eb7ef521b0175b,0xb4035002b417fa0568,0x1a82b21b821]) (by decide+kernel)
def stopd9_10:=stops 40 [0xd1582f52582bc4ac7f,0xec022f6c022fe7582f,0xde582fec142fd6582f,0x70bfb02f25f85fd82f,0x88bfb060bf1960bfb0,0x17e90374bf9c90bf48,0x88ee13a3b84e8fe901,0x4bf0bf485fa4785f85,0xfe90c15e90e17e905e,0xa3f9bc8fe2ee3d8408,0xfce0cf2fc206795e3c,0x6797ef033cbf0419e5,0x6797e19e2f25f85f8,0xbf0db085f845e32fce,0x11794]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 459 2159 [0x1effb5c0569f64acb5,0xf5660ce802b4e40813,0x908caa65d9986899b1,0xac0cc2e24d9347f226,0xe6fda5206a04b606a0,0xd7d88ab0234f8c3f38,0xff1d206a0494e471e8,0x695b1f6460cec0350c,0xf22ab02342745697b6,0xb52d95a0699c92ddd6,0x4e2e554dab76b8b914,0x7317dac137d9bda4b6,0x9a4b55feaf926e867e,0xf7ab695604090f9748,0x27f644cd50b86807b5,0xa0c0cc34563a5de4af,0x55e494e3a390fe4c91,0xf93246a55e04283f92,0x100271c95f8c8c6366,0x86823d083c05c8e558,0xc08d3cd1bc6af333a7,0x95a47fc650e9a79be0,0x933098fe657816003b,0x9401b71c4956912746,0x8cc4e734b0c1a304c2,0x1732d4bc7625a8d51,0xc4c3470295021001b8,0x7a374e83420d2d3500,0xa9c80ee06900b11e89,0xc865a589b627796c22,0xe4e3520c07729fdafc,0x5f1291febf06afb55,0xeedb3487fafc899644,0x7e98fc05f15e4afb4e,0xd3797f9e22b01a48cd,0x34e0180a70e3f57aea,0x202e8131fc87f06af2,0x2eadecb08ae0694042,0x900ba82e4931aac883,0x5e7d861160261a5810,0x8a6891635190f65d1b,0x96a2f48a9555fe4042,0xda8fe91e895ae2d489,0xe6d0772529264a3224,0xb234da930d384ab493,0x2f76929b5c4112564e,0x372b63764e92964d26,0x872b5f606a18e8926f,0xec9bf66ff391578ff1,0xafed2942e30654b738,0x893cda5281b351fae2,0xf92a2d537b4ad2d42b,0x2e81b97b062b3b1fb1,0x84c4a457b08903ec13,0xc9297a2a524f90d3c0,0xb1e6c7d9e]) (by decide+kernel)
def stopd9_11:=stops 40 [0x42fc209e97e14e10bf,0x2ba10bf0827e5f8ed8,0xbf203f84205f8ae8fe,0x7042fc20da97e29610,0xfa2085ea2085fae1fd,0x410bf081ba5fce085,0x850bf5810bf0410bd,0xbc97e17e10bf7810bf,0x42bc6042fc21c2fc20,0x22ec2182bc2182fd80,0xb4bf2db445ffc1efe2,0xaf0b5445f8968fe884,0x7a2905f85a8de16a88,0x1206f903fa2905]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 702 2284 [0xdf249db2655479437b,0x5000b90b6ca1817213,0x9d8c9e5eed4ad923c3,0x6116c0d507100ce2a2,0x1aa8cbad08cfe6a9ae,0x593cbdb99266533df2,0x806ac15a0388c9ba52,0x11700ba5aa8ad8308b,0x49b8cc6261ab82bdf2,0x5df86a6312b02b007e,0x694f24f62e9074fd23,0xe1b05e04d3cdd27a22,0xa269d3aa5cd06b0052,0x6040856ba1ea57f810,0x1401b9017900b2223b,0x4311740d64bfc29802,0x38ad18b6ddc4d8ff93,0x7a8a5a17fa0400470b,0x260d3df21ad0102c81,0xd24a797bbfc5c98198,0x141ad86c17a085d5d3,0x908448d0bbbd5d39a9,0x9a63d3bc0cc035c1ef,0x532042a037402f624,0x90822f01ae805905a9,0x16413e4a3f6bc19de2,0x5f9b5c49089e0cea30,0xc9172bfce500fa13bc,0x88b96adb64dfb77918,0x69b1265f40cc0bef97,0x8c498d42e9779f0c04,0x522035e00cc05d9525,0x1a3c62244c9326b3bc,0x1af9c93bfc8d0b8b81,0xcc0a662672920468f6,0xd5ce38bab266c08000,0xf50ff53160234a7b39,0x68951aa568a8080396,0x74a46c0468b736f644,0x806ec05f0e59d11324,0x48c0d8002340a68085,0xe67b20ecf63011a531,0x7f8eac990badf47e38,0x503419e526cd22a9d6,0xe902344a4fd0ba7a03,0x7c0d8403302f462938,0x54517981b126149011,0x8460397b0da416d713,0xf6e02b0b5f56299536,0x8b5693733e52aa5d72,0xdc5457d58461036a19,0x1887be436b05b52e01,0xdb02174937d993461,0x55e92797b48b925ef9,0x1dcf2265cbda6d0db4,0xc23181b70cd5ab4060,0xc17d18572aeff17c08,0x32a354ab97b0dbc7b4,0x5f82172792b7d0b91,0x900dc00a6c085c06f0,0x5cb9495a066149411,0xbd289516b97bbfc07d,0x986e22305fc6942faf,0x279ab8d7203e8fa85c,0x5380430037a03003da,0xcd03b0a4c08ca06e40,0x6fdb2a49189294dda4,0x1b0c973364da95d932,0x6d2142a5294946eddd,0xd67e8146730e50d2ee,0x1253c8392a3b028ce6,0x5bc8983daec6cdbe1d,0x231b7cba3a1b970178,0xfa13be237127f66a89,0x268303308f49d36380,0xf4499dafb3a987f24b,0x1fe5d27ac403e871b8,0x5006ea131fd2cbbc8d,0x92ce63538c3f8a5009,0x9937ec0cc36dde938a,0xa03e88abef9c342fc2,0x93685284c5317790af,0xe4c9bf74a89e4485c9,0x6229462807d1357242,0x1f426efd499345d46,0x3e9c81640bdffcdae,0xe35857d1de29481bb0,0x4a5a3b28fb6545aa46,0x407d3efa5206c49172,0x54095206ee71a1724a,0x27a2aeb3c2d5830a]) (by decide+kernel)
def stopd9_12:=stops 40 [0x9c889f44089f4408bf,0x9797e14288bf5888bf,0xc2fde222fd1142fd10,0xc2fd11a2fc6222fd11,0xf9c25e5fce0a12fe72,0x770d71dc35c7f9c50b,0x11fd0547f13b1fc34c,0xfd606e97e083749f40,0x2fc4bc374bf0a10dd2,0xa408bf0441a5f940dd,0x4997fa0117e085d4bf,0x5f82e85f855822fc10,0xfc1102fc2347f08d04,0xc2045f82e05f844822,0x843f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 906 2323 [0x977c93343bfc54cdbb,0xc204bf18e4ba90e4b1,0x1937192581b0c4c484,0x99d1937eeec99c099b,0xd76e49a0099f099e0,0xcc0ac9b764d08ac92d,0x98b21937134473692,0x8ad9db6f590f6e40a4,0xfb496736c9a41de4d1,0x1934c43934a724c60e,0x9a81deaab269c77cdc,0x92d013542b3b26a4e4,0x9ac2d26ac078e4c696,0xd1ad25a426b4566cdc,0xefdb6f1a1c98e21937,0xbf75bcdd92d40a4d70,0x724d79764cc1f49822,0x82b26b8649b01deddb,0x693643be6e4d896817,0x4c191f92ee5b764b58,0x64d21f5ba6bb266486,0xb0dec08640604e62fa,0x4bfd7cd896c09641db,0x4077f8449900dc92f0,0x99b29931e130a1325f,0x64d9867b372dceec,0x52ec99b15ed847926d,0xd77abfac83349b609b,0xc04db9c816412443bd,0x806080bd57e99b764d,0x625b42594bb0df0086,0x9861de4bc92ff5f2,0xe673536e1aec99c099,0x39c87000ab64ce0add,0xb80a41b6626e415c23,0x6f05b8726ecb49ba15,0xd8e6937c2b72b26f42,0x702324e00aed26fcb5,0x7138243b6accf88d00,0xbf292a6571b902c407,0x389c109bc09c209dd9,0xdc7307045d853a037c,0xabdd13cc9531386628,0x3085a4e284e2049a8f,0xb0706053c0436037e0,0x4eb5de26da9371addd,0x438030a126c3daf54,0xacda36bc88d25d8708,0xebb2468f357f810a19,0x304eefef7ae6d0775a,0x31a1eb761c304e384e,0x6ec9a109c82d75d933,0x9cc09cb09ca09c9193,0x139c5bb76b89cd3914,0x4e39b7b49d0057139e,0x21c0bd09d1303667b6,0x20001ff09d331c9d2,0xdb2a817a43c9d509d4,0x9d909d809d711c9d60,0xa86302f487927a0be4,0x4ed84ed1e15993aa13,0xe84ef84ef04ee84ee0,0xf70369cc1c3810f810,0x9e221c9e109e015e7,0x7615a667426d31c9e3,0x3c8127c126e3d2698c,0xe621e6e69bd9993ca1,0x427a427a0e49e731c9,0xec09eb0d93d478501a,0x963199a56664f68f49,0x7a427a0678c93f11c9,0xf03c4f784f70cab2f2,0xf3fe49f309f209f109,0x18e4fa90e04b04fa0c,0x4004b19f827627e4fb,0x53f25001715b710c1c,0x9abc9b0e4fc1e27dc6,0xc008609fb09fa09f91,0x9fe31d1c9fd009209f,0x7678a79b1e8c4ff94c,0x10e27f028048728009,0x165028502050188e50,0x1613a811b402180e30,0x25044725592866859b,0xe4f504ed1ec604316f,0xca0600920a010a003e,0x9f70880063864a0725,0x2b196df7fb8d9f21c6,0xfbedd9c7f558152726,0xd3b6c7282828242820,0x605059cb3021887faa,0x632aab2acc50698e50,0x8fbedc9eb0d93b813b,0x422142023fd283c283,0xe038e3ee11080c78c9,0x2aab6d0343b60d4c46,0x50785070e27f07ff0e,0x150a140a133c50912e,0x92038f0516cf934a,0x827f0340923eeac0a9,0xbf9285cc7972858021,0xc4632995961676f2b1,0x483792841270632518,0x286c28682864286002,0x602d02870260ff756e,0x4024837927273a3558,0x9c72880287c2878287,0x51205118cca220a213,0x28a0289c3651305128,0xf428ac28a8020028a4,0x102145a145843fd27,0xba13ac124a1248145c,0x93de13dc13d813bc13,0x47284897280802005b,0xe83128b428c0c728bc,0x222019001880224c,0xf8d846f0390008002a,0x9c9099d0c3667d9af6,0x186f93e0789d711c5c,0x517850985080503050,0x11de4cf0040851818e,0xb3e69e1c88f4223019,0x3093a0c2647c6cf333,0x4032678f2b0350e494,0x331c3946414625d939,0xa34396604018f228a3,0xa380a370a3621ca350,0x9f11e93b01bd95b68,0x44281c97281037c9f2,0x7c28e828e4c7285028,0x7a11200c900c48ef26,0xeb35cd2e23814f0e48,0x88e3f9396133e182cc,0x1c9f309ed09df3c4ec,0xa153e940a2381022df,0x14741472638c4a2d0,0x894064c67c9334134,0x6a08ff137d0e4c0204,0xc87fa50b004094f560,0x6caf1f9020028b428e,0x3b395180c8ece33394,0x3c16c9cc09a0094409,0x62828fcd4a3e0a3d0a,0x2040a84087807000,0xa6b7db1fe1611c40e5,0xdae0204a7ab2900e62,0x102015a13c7e6ff18,0x13345c78d63992cd6b,0x14841482]) (by decide+kernel)
def stopd9_13:=stops 40 [0x9797e14208bf5808bf,0xc2fde022fc1142fc10,0xc2fc11a2fc6022fc11,0xfd609197e12e3f84ba,0xf9b3ac2fc4dc7f1231,0xb778b0b7c83facc85,0x47f5860bf18b0bf587,0x6f1fc7747f11b1fd7b,0xff687f3691fd7bc7f2,0x50bf7850b7c43f8e28,0x8fe1cef0bf2860bf18,0x2fcb747f785ba5f873,0xbfb83fbcb85fd9fbc,0x18f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 819 2557 [0x8522052198dc4b7155,0xb0524052385230522,0x55166e394305a50405,0x582390cf902900e681,0xb3f0c52497cb6daa27,0x431e116a1585d2ccfb,0x981a5258aca4a21c0a,0x40293c2938fb949a14,0xe6c08980650294429,0x4a814a614a4738ecf9,0xc75652a98ff75b06c9,0xb329642960295c2958,0xa429e52e052d852d1c,0xe7017f5eaa52e8ac0,0x52f852f10f0e2e5f,0xa630a623966530853,0xa64a651581487dca64,0x43a14327df6f2ecf99,0x1ce811380ca8ce3ed9,0xe84687a55a6f2e2398,0xec554a6631e1d6f1f6,0x2726c3db12b1dc0862,0xcdafdeff5c50d16941,0x47419f3761cf02aa2,0xc14ce144ee71544ec,0xd1fd841a836174a301,0xa4c21ca6831ca4a2e,0x10c016859ed0eaca66,0xc729a42830282ce598,0x87bba7cf314cab29a8,0x58663f7bfd2878286c,0x8711d40e7cbb08a006,0x41343d26d37c4d95fd,0x5db445f4d5949a23fb,0x3260200287c97faf43,0x1e1b64ca3321f38e4d,0x97018b15e2aa652085,0xa23b1761d00f422901,0xd4fed02d4934becf9f,0x535851485141cb52,0x829b429b0bbc55b604,0xd18d6c7c729b887292,0x146a146872cc08000a,0x5eabf4d594e04394de,0x4c7288097faf3b5dac,0x98018c15e1a290828f,0x1dcbb0e847a11514c1,0xd350d403522d8937d1,0x14e22bf93b86e571f0,0x91cdb29ccefed714e4,0x823c005801ec82aae2,0xfad0734fcd3fb6a276,0x292489482b20cddfa,0xefed83995e4d52602c,0x149014ec2b29d429d0,0x7fb5c0580294f014ee,0xe53d853d0cb8a7936e,0x4fa2b9fdd6fd94f84f,0x9fc29f8667f2e19dc9,0x7254100ee2a042a002,0x4d16ea52506d7f06b,0x61a53d05388efa04c0,0x5d68130150a1508150,0x5c53d853916ab291c3,0xa890a88392a1c2a18d,0x301cb23fb40980a480,0x4ee047903db009802a,0x69f5b0f6c41b8068fc,0xc5458545052596aa0c,0xa4c0dafca8c0a7e01d,0x54705468eb76d5da4c,0xd607b80548039847e,0x29ccbe1adc39b6e18,0x56526966a3f29fc29f,0xee138a23d02f0f7427,0x6548054793e3150014,0xda5488e14a8a15dae2,0x53c023d9af87bc3dd7,0x9da5458ac9cf6c5408,0xa4c276ea52905490ac,0x39a152a15282b293c2,0xbd618dbf307be054c0,0x1600cd052a052990aa,0xce4a9609ebcda1f081,0x94aa56a293c2a602a5,0x1529c2fd0f8827af2a,0xc8ae195325a52d852d,0xb838a9a159375bf652,0xc07cc3d4987c83be94,0xd6d714ba53a29642a6,0xe9bf866fc47c03e52d,0x2640d97c69e5b096d,0x2796298c29887d5469,0x5953c153a38a9c00d3,0x11bf2a80b4a610a9f1,0x5a5510ac0ac1dfb4aa,0x3be5520551853205bb,0x52045c039c0338154a,0xaf2553023e81f39685,0xf0d6e10de3357e5539,0x530855505549c95504,0x15565a04d0e2994a14,0x78acaad0aa31d69558,0xdd7e03501f4015500e,0xafcaae0ef6f35b83b6,0x40aa005f6ad94cc4fa,0xe3d06742aac72bb4aa,0x9dd9ccf88fc07d2045,0x695625a4cab0192abc,0xaccb592ac867dc04d1,0xab05655285509afbd2,0x311fc0fa808c006782,0x7d60b6f3b772b3b31,0x9d5b5709de09000162,0xc4289c6757d53da0a6,0x655a1f60a6b55baa02,0xf7f6d701620aacb562,0x4ce3b9b55956a1375b,0x6c1b5fb8aae3e95181,0x5a4cecab71d6813415,0x2ae82ae476a55c0a73,0xc4edafc09a0abb0b56,0x103ed009a02ac01d01,0xfb343166cafc4f0048,0xfc12d3a3013460cdb7,0x829a0db9b45a329ad5,0xf0fb8272af42af0026,0x9b3d0d6eb138a24102,0x7813b5d7655f855f13,21]) (by decide+kernel)
def stopd9_14:=stops 40 [0xf18f1f463c7f7868bf,0x7847f2b91ffc0fbe07,0x3ffe1fd69c7f5e71fc,0x1a2fc61c2fdd0fe502,0xbf0f3185f8c4172fce,0x2252fc62fc97e30b4c,0x8dcbfbc3fde185f8c,0x6185d8c205f91b8fe3,0x64617e304dcbfcc3de,0x697e4723f8c2392fd0,0xb1fc9e47e5db1f8605,0x7b243e921fc62c7d18,0x6e4771b91fcb64]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 586 1007 [0x120c57c9ed396eb6bf,0xabd2bf1e2c20581c84,0x929811665d958013b4,0x1056097630482cf056,0xb10264a5056196ea56,0xcdf343ed2832b2b142,0x6811080c140b3e1284,0x129c129a11b4116a11,0x1695921590158e158c,0x576566856605658565,0x2c30582e382d002ae8,0x8e61ebcda1fa0dfb4a,0xa5deaabadbb25282b3,0x95108b708861c287e,0x6884cad00acf21c952,0xa41375bf70f764a805,0xdd87ee399254c75d95,0x5d764a8056980f987a,0x38168c12100fe0b75b,0xb045c83c6837c16f18,0x3c68506050584d884a,0x25542b582656a856a0,0x90ad82d715ae5bf366,0x4b73e63795b413b4ad,0x4f62b702b6c2a3429a,0xe43fa2d5059bd6881a,0xe08fc4850ade352b74,0xe10ae00adf391be418,0x95708ba078e09550a,0xe22dd6989b8a6a09b2,0x7695b615b00bcae30a,0x1fd8f69c9cc5710e2,0x28c95c80f1e3b9e243,0x96eb4d1f95cc5b7657,0x8fcadc0ad915f7a573,0x24381fe14e4d62b8c,0x49ae68c57403c8037d,0x18aea05e57482a9831,0xe44d4ae9048924b6cd,0xaed0aec0aeb1d215c1,0x77857702931000cad8,0x30af2392bc48657805,0xbf52bd4d898af40af,0xc57c057b84f0f995ec,0x57d857d057c8c93ec4,0x62bd8d45ee06c43926,0xafc0df743fd398bf2b,0xc15fa10e2131e5fe4c,0x531e54fb2bfce7995f,0x1220121e15fc15fa,0x581858105809b6b16,0xddb494dc8fe5828582,0xbc89e409146dac1ff0,0x10b00fec0f840f2c6,0x21e120c120a1112111,0x1404da04d9848817f9,0xc58305578547851485,0x2c282c24b4b080b071,0x2c2c1fc9ab2b902af8,0x586858600f9a7cf6d6,0x559375bf6c9bf65870,0x961e320cd29ac2560e,0x2904e6ff2c442c4017,0x857581ff94e496249c,0x86858604880487857b,0x6374d2430bdfe58905,0x98200057c1a95d4091,0x580057f842c83cb858,0xa053604da858905870,0x277658b858b058a858,0x85a07f707c3079835,0x369764db04ac84c88a,0xc572855f8558054805,0x9c5123017880813eac,0xa0b0107990b190b180,0x1415785a0e58a04cb1,0x962a163a1638163615,0x2c78072c58b5c58d96,0x60cedc4d5da0e58f8e,0xf2c802b982ac429b88,0x659205918591059082,0x8f69c8ec55585710e2,0x40f343257702468202,0x14274e58f16962e160,0xff20f8c0f366b76e1f,0xcbb26eb7eeec990b80,0x4080c13256c21741f1,0x6164c164a5d8a6a096,0x505949a9650164e12b,0x65a5a5960e2cac2659,0x687da44691595965c1,0x713d64f99b766e1a1e,0x53604f404b3048f040,0xa07c907c8079f079e0,0xb2f085f085e07fb07f,0x59984cb320b310b300,0x20417659b059a859a0,0x6a29b827a825a02480,0xc990c00ff80f940f40,0x1ff41f2ce4b3701dca,0x8816134f1a1d675d93,0x167216705d]) (by decide+kernel)
def stopd9_15:=stops 7 [0x8fe8263fa81fc5ac77,0x3771fd7c47fec3fa08]
set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 118 431 [0x40c02b7023c01d60ad,0xf00eb80d900d89764c,0x59d859d015c811f811,0x24081a5d967a16786a,0x8abe0a7209ee096a09,0xf9a0f480f460c1e63,0x18111610c610c40ffe,0xcfc7167c122e122c11,0x4b98a400b410b402d2,0xab20a912eeff2d08c7,0x8642ed32677badbbd4,0x92d0c07732ef3495c0,0x5598ad156bbafc8003,0x2015d812080ec00da0,0x494040f09968a6a5a,0x6607a706fb0639053b,0x8a350a3409b809b708,0x59375bf77f8b9fad6b,0x25a300ee5b29bc4099,0x345dad29c034990047,0x15ce1]) (by decide+kernel)
def stop_d_9:=((((stopd9_0 ++ stopd9_1) ++ (stopd9_2 ++ stopd9_3)) ++ ((stopd9_4 ++ stopd9_5) ++ (stopd9_6 ++ stopd9_7))) ++ (((stopd9_8 ++ stopd9_9) ++ (stopd9_10 ++ stopd9_11)) ++ ((stopd9_12 ++ stopd9_13) ++ (stopd9_14 ++ stopd9_15))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl9_0 stopl9_1) (LevelN_append stopl9_2 stopl9_3)) (LevelN_append (LevelN_append stopl9_4 stopl9_5) (LevelN_append stopl9_6 stopl9_7))) (LevelN_append (LevelN_append (LevelN_append stopl9_8 stopl9_9) (LevelN_append stopl9_10 stopl9_11)) (LevelN_append (LevelN_append stopl9_12 stopl9_13) (LevelN_append stopl9_14 stopl9_15))))
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:607=stop_d_9.length:=by decide+kernel
abbrev stopL10:=LevelN true stop_T 10
theorem stopg10 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 9 280 280 607 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_9 Wp hs=true):stopL10 Wp:=levelStep_fast (nl:=607) (nx:=stop_x_9) hs stop_cfg stop_l_9 stop_n_9 rfl h
def stopd10_0:=stops 40 [0xb543fd01ff90fe207f,0xf007f1051fc30fe007,0xb1fc3047f1331feb0f,0x3947f0eb1fc2947f0f,0x61fc50ffa87f2351fc,0xa41fec0fe387f8c3f9,0x9c3fa21fc20fe19e3f,0x847f583f821fc3747f,0x1fde0fe507f12f1fc2,0xf183f9c1fc5e47f0bf,0xc0fec07]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl10_0:stopL10 stopd10_0:=stopg10 (stoph 1018 280 [0x95644cadb145ad0aa7,0x54a5294a52e2fb2b94,0x95644cad24a534e42b,0xb7c516beaa9d294a52,0x94a52e2e7e52559132,0x512b22649b69f54a52,0x54e94a5294a529e48a,0x294a529499cc4ab5a1,0x6a9a74a5294a5294a5,0x6d4d46eb12b2266db1,0x294dba925294a52e2e,0x315a9a74a5591324a5,0x294a53c95392b2268b,0x52eb6bd12b2274e9d5,0xcad4d98b54d3a5294a,0x927aa5294b8b92264a,0x9a69d5a529b5294a52,0x2971734e4acad55d88,0x294a524c95d395a9d5,0x56af0c5aa69c9294a5,0xd2e2e5526565eb5226,0x5294a55ea494ddea4a,0x98aed34e4d36a5294a,0x9d52971734e44cad66,0x294a5377b2a9c8995a,0x4e3919946d69d294a5,0xd2d4b15a4699d53ae9,0xc94a66256fda55a524,0x93b282ca8325294b48,0xab6b4e6cb1f6d6a24c,0x954aaa95aabad116c4,0x91324a529701ba2a29,0x25644dba6a7d6d4a55,0x4b7ab35e689a6429b9,0x953b6d6eb4ee24a529,0x4658d92ad2926971d9,0xb18d963ed91c678d93,0x92556baa935ae88b62,0x94b3b6dad3a5294a52,0xad5e28986266c31f4c,0xbed2ad2ffb2536947a,0xf4b252b1689132d4e6,0xbb2dacc3332cc94a52,0x63f190f647993e626a,0x5d78a23589a6d69ced,0x30836451535a8b552b,0xcd4fa9356494a6d4a5,0x191e6535b92565693f,0x5294b1aa95ea89c63f,0xb4a3d1456c4d3a953a,0x892ac9308b31a65449,0x658997c66499ab66ed,0x4d01644592164cd943,0x11ec4eb162c5fb1a6c,0xb4de9c546ab55a6bcd,0x729b5a74a5294a5292,0x920650997168a19a16,0x48916493ccace2640d,0xf728b125292699749b,0xea7d62ac7443312cd,0xa637618944959ca3b5,0xda266dd9d167819294,0xd99476561969661dae,0x5a73e1908646592764,0xeabd6aa20188e6279b,0xda94a65a688a4a7752,0xc9132b6476a7d55934,0x2c91327ecb0b320d77,0xe94a56d54ae744bb20,0x6d22218a6d6bb4ea54,0xb8c9a93d1249944a4a,0xe933a6cf6b3f6cfe34,0x2c6cb9b30acd1337cc,0xc89b248c9a3286ca8b,0xa962e58ba634595a04,0xab9573a21188562718,0x92a4d49e9f53faaf59,0xda8067159f16725294,0x234c4d6a6631b5a768,0x2c9499ed4031b0c7c3,0x8549afb453b5a62314,0xe64a52ad3713b4a29,0x936b9ad7419e567f1a,0x271b1e8c81b22adad3,0xf526ac8a526a634e69,0xceab402ce25748b269,0xd34a79569d0c843366,0x312ba51934fada5e94,0xcdab3aecf6b406d0b,0x90a647592e626afb34,0xd56688d63518ea63f1,0x2d02b38926695d36a7,0xb344dad3b6ed4cb3b,0x6a658ec6569832a0cc,0x62f9ad3698b564a4e3,0xa3f512afd7aa219893,0x688593312d56a49917,0x5a99bf6b5e167e1a0d,0xbb6b4ead3865319586,0xaac992538ebf5114c4,0x68519c44ea96bb4d3e,0x279ad4fd95f67199e8,0x134d3eb6eaa2158916,0xf53404d0b3456d56b1,0x2accb0b2e8cdab390c,0x818e963fd95a66ca0b,0x54baa9d6ca21d89362,0x2cf5b406d0bb458c94,0x3332ccd3336cce4b57,0x328cc4d7964ea54e4c,0x3818ee6af59046569c,0x88624a4b5622f58d36,0x4da892e6af577a2ad8,0x3c62547e94534a24da,0xccecb137eda13689da,0x52a756cb334ccdb338,0xfe8cb63858ee63f18b,0xd34faab2b49366b253,0x87da336921ad762b6e,0x9b267099d26795a076,0xf0c8332bec4d926689,0x44b164c5f31aac75b1,0xd2a05110c]) (by decide+kernel)
def stopd10_1:=stops 1 [0x687f]
set_option maxHeartbeats 0 in
theorem stopl10_1:stopL10 stopd10_1:=stopg10 (stoph 27 884 [0x56929ada62b534fa93,0x119d4679da096885a3,0x3240cad5466919b467,0x3eba51aec76b1f4c84,0x21a5d5]) (by decide+kernel)
def stop_d_10:=(stopd10_0 ++ stopd10_1)
theorem stop_l_10:stopL10 stop_d_10:=(LevelN_append stopl10_0 stopl10_1)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:41=stop_d_10.length:=by decide+kernel
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=41) (nx:=stop_x_10) (stoph 22 280 [0xa5294a5294a53f2929,0x125294a5294]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 8632405420985155584
def wit : Circuit := ⟨[⟨.and,[1,3]⟩,⟨.or,[0,2]⟩,⟨.and,[4,7]⟩,⟨.and,[6,0]⟩,⟨.not,[9]⟩,⟨.and,[4,3]⟩,⟨.and,[5,4]⟩,⟨.not,[12]⟩,⟨.and,[13,7]⟩,⟨.or,[1,14]⟩,⟨.or,[8,5]⟩,⟨.or,[11,15]⟩,⟨.and,[16,10]⟩,⟨.and,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 17) (p1 := 49) (p2 := 51) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127657__k14

theorem PEqualNP.Outside.V_meta_127657__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8632405420985155584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8632405420985155584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127657__k14.upper, PEqualNP.Outside.V_meta_127657__k14.lower⟩
