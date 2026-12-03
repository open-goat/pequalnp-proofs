import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127870__k14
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
def g_bank:List (List Nat):=toC16 [0xffccffccffccffcc,0xffff000000000000,0xaaaa0000aaaa0000,0x5544554455445544,0xffffaaaaaaaaaaaa,0x5555555500000000,0xeeeeeeeeeeeeeeee,0xffff0000aaaa0000,0x3300330033003300,0xffffffffaaaaaaaa,0x5544ffcc5544ffcc,0x5555000055550000,0xaaaa0000aaaa,0xf0f0f0f0f0f0,0xeeeecccceeeecccc,0x3333333300000000,0xfffff0f0f0f0f0f0,0xffffffffcccccccc,0x5555000000000000,0xe0e0e0e0e0e0e0e,0xffccffcc00000000,0xaaaa0000ffff0000,0xaaaaaaaa00000000,0xffccffccffcc,0x5555ffff00000000,0xffff0000,0xffffaaaaffffaaaa,0xffffcccccccccccc,0xaabbaabb00000000,0xfcfcfcfcfcfcfcfc,0xaabb0000aabb0000,0xffffffffff00ff00,0xffff003300000000,0xffffffff55445544,0xffcc0000ffcc0000,0xaa88aa88ffccffcc,0xffffaaaa00000000,0xff00ff00000000,0x554455445544,0xffffeeeeeeeeeeee,0xffccffcc,0xaaaaaaaa,0xf0f00000f0f00000,0xffff00000000,0x5050505050505050,0x5555aaaa0000aaaa,0xaaaaaaaaaaaa,0x5544000055440000,0xffeeffccffeeffcc,0xe0e0c0c0e0e0c0c,0xaaaaaaaaffffaaaa,0x3333000033330000,0xaabb003300000000,0xf0f00000f0f0,0x55555555aaaaaaaa,0xaa88aa88aa88aa88,0xa0a0a0a0a0a0a0a0,0xf0f05050f0f05050,0x5544554400000000,0xffffffffaaaa0000,0xf0f0f0f0,0xfafafafafafafafa,0xcccccccceeeeeeee,0x50505050f0f0f0f0,0x5555555544444444,0xffccaa88aa88aa88,0xf0f0f0f000000000,0xaaaaaaaaffeeffee,0xffcc0000ffcc,0xaa88ffccffccffcc,0xffffaabb00000000,0xffff0000aabb0000,0xffaaff00ffaaff00,0xfffffffff0f0f0f0,0xddddddddcccccccc,0xffaaffaaffaaffaa,0xffff555500000000,0xffffffff5544ffcc,0x55445544,0x5555555555005500,0xe0e0e0e0e0e0e0e0,0xffff5544ffff5544,0xaaaaffeeffeeffee,0xf3f3f3f3f0f0f0f0,0xffff0000f0f00000,0xffcc5544ffcc,0xffcc000000000000,0xffff0000aaaa,0x8888888888888888,0x2222222222222222,0xfff0fff0fff0fff0,0xff000000ff0000,0xc0c0c0c0f0f0f0f0,0xffffffffffff0000,0xffccaa88ffccaa88,0x554400005544,0xf0f0f0f00000000,0x5544ffcc00000000,0xffffaabbaaaaaaaa,0xffff0e0e0e0e0e0e,0xffff0000cccc0000,0xff000000ff000000,0xffeeaaaaaaaaaaaa,0x55445544ffccffcc,0xa0a0f0f0f0f0f0f0,0xaaaa000000000000,0xf000f000f000f0,0xaabbffff00000000,0xeeee0000eeee0000,0xffff5555aaaa0000,0xaaaaaaaa0000aaaa,0x5500ff005500ff00,0xffff000000330000,0xffffaaaa0000aaaa,0xffff554455445544,0x3333333333003300,0x5555444444444444,0xaaaaffffaaaaaaaa,0xaaaa0a0aaaaa0a0a,0xaa00aa00aa00aa00,0x3030303030303030,0xf0f0e0e0e0e0e0e,0xccffccffcccccccc,0xaaaa0000aaaaaaaa,0xa0aaaaa0a0aaaaa,0xaaffaaffaaaaaaaa,0xddccffccddccffcc,0xffffaaaaaabbaaaa,0x5555ffff4444cccc,0xbbbbbbbbaaaaaaaa,0xffff5555ffff0000,0xf0f00000f0f0000,0xfafafafaf0f0f0f0,0x55440000ffff0000,0xff55ff55ff00ff00,0x5550555055505550,0xcccc0000cccc0000,0x5555eeee4444eeee,0xaaaa0000ffee0000,0x55550000ffff0000,0xff00ff00ffaaffaa,0xf1e0f3c0f1e0f3c0,0x5544ffcc,0xffffccffcccccccc,0x4444cccc4444cccc,0x5555ffff0000aaaa,0xddddcccccccccccc,0x3333333322222222,0x7777000077770000,0xaaaa0000ffeeffcc,0xffcc5544ffcc5544,0xf5f5f0f0f0f0f0f0,0xaaaaaaaaaaaa0000,0x1111111100000000,0x5544000000000000,0xaa00aa00aa00aa,0xffeeaaaaffeeaaaa,0x5577557700000000,0xe0e0c0c0e0e0c0c0,0x5544ffccffccffcc,0xffff0000a0a00000,0xc0c0c0c0e0e0e0e,0xffffffff0000,0xeeeeeeeecccccccc,0xfafaaaaafafaaaaa,0xeeee0000eeee,0xffffeeeecccccccc,0x5544ffcc55445544,0xffccffcc55445544,0x5050f0f05050f0f0,0xfffffafaf0f0f0f0,0xafaf0000afaf0000,0xaabb0000ffff0000,0xf0f0e0e0e0e0e0e0,0xaa880000ffccffcc,0xeeeeeeeeeeee,0xffcc0000ffccffcc,0xffccffccaa88aa88,0xffffaaaaeeeeaaaa,0x3333000000000000,0xeecceecceecceecc,0xaaaa5544ffee5544,0xffff557755445544,0x33ffff00000000,0x50405040f0f0f0f0,0xffccffccffeeffee,0xaaaa0000bbbb0000,0x5555aaaa5555aaaa,0xffffcccceeeecccc,0xffaa0000ffaa0000,0xffffff00ff00ff00,0xaaaafafaaaaafafa,0xaaaaaaaafafafafa,0xcccc0000ffff0000,0x55ff000055ff0000,0xffeeffcc00000000,0xffccaa8800000000,0x5544ffccffcc,0x5544ffcc0000ffcc,0xeeffccffcccccccc,0xffcc554455445544,0xffff0000eeee0000,0x5555000044440000,0xddddffffcccccccc,0xffff5050f0f05050,0xffff000055550000,0x5f5f5f5f00000000,0xffff0f0f00000000,0x55550000,0x555500000000,0xa0a0a0a0f0f0f0f0,0x50f050f050f050f0,0xa0a0a0a0a0a0a0a,0xbbaa3300bbaa3300,0x555055505550,0xaa88aa8800000000,0x5555aaaaaaaaaaaa,0x5555000000110000,0x5577000000330000,0x5544ffff00000000,0x5544000055445544,0x1111ffff00000000,0x5555505050505050,0x5050f0f0f0f0,0xffccffcc0000ffcc,0x505050505050,0x5555ffff5500ff00,0xffff0000ff000000,0xffff0c0c0e0e0c0c,0xaa88ffccffcc,0xaabb5544aabb5544,0xaabbaabb55445544,0xffccaa88ffccffcc,0xfffffafafafafafa,0xfafa0000fafa0000,0xfff00000fff00000,0x5454545454545454,0xeeeecccccccccccc,0xccccccccffffcccc,0xffeeffcc,0xffffaa88aa88aa88,0xffee0000aaaa0000,0xbbbb3333aaaa0000,0xffeeffeeaaaaaaaa,0xffff000055440000,0xaaaa0000aaff0000,0xeeeeeeee00000000,0xffffaaaa,0xbbbb0000aaaa0000,0xf0fffff00000000,0x5555555555550000,0xf0f0000000000000,0xfafafafaaaaaaaaa,0x2222000022220000,0x8888aaaa8888aaaa,0xccff0000ccff0000,0xffccffeeffcc,0x5544aaaa5544aaaa,0xeeee0e0e0e0e0e0e,0xaa880000ffcc0000,0xeeee0e0eeeee0e0e,0xffffffff0000ffcc,0x1100330011003300,0xffffffffeeeecccc,0xfafaf0f0fafaf0f0,0x3322330033223300,0x5555555550505050,0xeeeeeeee,0xffffa0a0a0a0a0a0,0xff55ffffff00ff00,0xfff0fff0fff0,0x5555000055000000,0xaaaaffff00000000,0xff00ff00aa00aa,0xffff0000aaaaaaaa,0xc0c0c0c0e0e0e0e0,0xf0c0f0c0f0c0f0c0,0xffff00000f0f0000,0xf5f5f5f5f0f0f0f0,0xfffff0f0fffff0f0,0xcc00ff00cc00ff00,0xc0c0c0c0c0c0c0c0,0xffccff00ffccff00,0xffffccccffffcccc,0xffffff00ffffff00,0xeeee4444eeee4444,0xffffaaaa00330022,0xaabbffffaaaaaaaa,0xffee0000ffee0000,0x3333333311003300,0xa0a05050f0f05050,0xf5f5fafaf0f0fafa,0xf0f0c0c0e0e0c0c,0x55445544ffff5544,0x5544ffff55445544,0x30f0f0f0f0f0f0,0xaa88aa88aa88,0xffff0000ffffffcc,0xaa88aa88ffccaa88,0xeeffeeffcccccccc,0x5050f0f0f0f0f0f0,0xffffffffeeeeeeee,0xecececececececec,0xdcdcdcdcdcdcdcdc,0xaaffaaaaaaffaaaa,0xaaaafafafafafafa,0x5555550055005500,0xfcfcccccfcfccccc,0xfcfcfcfccccccccc,0xccccccccfcfcfcfc,0xaaaaaaaa88888888,0xffffffffa0a0a0a0,0xfffffffff0f00000,0xafafafaf00000000,0xff000000000000,0xafafafafaaaaaaaa,0x5050505000000000,0x88888888aaaaaaaa,0xaaaaaaaa0a0a0a0a,0xcceecceecceeccee,0x3300ff003300ff00,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xfcfcf0f0fcfcf0f0,0xffee5544aaaa0000,0xaaaa0000ffee5544,0xaaaaffccffee,0xffffeeffeeeeeeee,0xffff5544ffee5544,0xaabb000000000000,0xffff554400000000,0x5544f5f45544f5f4,0x5544050455440504,0xe0eeeee0e0eeeee,0xaaaa5555ffff0000,0xffffaa88ffffffcc,0xaaaa002200220022,0xaaaaaaaa00220022,0x1111333300000000,0xaaff00ffaaaa0000,0xbbbbaaaaaaaaaaaa,0x33003300bbaabbaa,0x5555f5f50000f0f0,0xccccfcfcfcfcfcfc,0xeeeeaaaaffffaaaa,0xdddddddd00000000,0x5f5f00005f5f0000,0xfff0fff000000000,0xfff0fff0,0xffffffff0000aaaa,0xff000000ffff0000,0xf0f0000ffff0000,0xffffffff0000f0f0,0x1133000011330000,0x33ff000033ff0000,0xff330000ff330000,0x3300000033000000,0xccffccccccffcccc,0x5140514051405140,0xf1e00000f1e00000,0xffeeaa88aaaaaa88,0xffff0033aaaa0000,0xaabb00335544ffcc,0xaaaaffccffeeffcc,0xffff0033aaaa0022,0xaabb0000aaaa0000,0xffff0c0c0e0e0e0e,0xffff111100000000,0xffeeaaaa00000000,0xffcc00000000,0xf3f35151f0f05050,0xeeffcccceeffcccc,0xffffaaaaaaaa0000,0x55445544aaaaaaaa,0x5555000055555544,0xaa880000ffcc,0xffffaaaaffffffee,0xaaaa0000ffee,0xfafbfafbf0f0f0f0,0xf0c0f0f0f0f0,0xffff222222222222,0x5f5f000000000000,0xfffff0f0fafaf0f0,0xf0f05050f0f0,0xffff00aa00aa00aa,0xffffaaaacccc8888,0x3333222222222222,0xaaff0000aaaa0000,0xcccceeeecccceeee,0xf0f0fafaf0f0fafa,0xdddd0000cccc0000,0xaaaaaaaaffff0000,0xf0f0c0c0f0f0c0c0,0xf0f0c0c0f0f0c0c,0xbbbbaaaabbbbaaaa,0xafafaaaaafafaaaa,0xaaffaaaaaaaaaaaa,0x3300330011001100,0x3300330033223322,0x55005500000000,0xaaa0aaa0fff0fff0,0xccccfcfcccccfcfc,0x55445544f5f4f5f4,0x5544554405040504,0x5544554455440000,0xaabbaabbaabb0000,0x5544554400005544,0xffff0000cccc,0xfafafafa00000000,0xffffffff50505050,0xf0f000000000000,0xf0f0f0f0a0a0a0a,0xf0f0f0f050505050,0xff00ff0055005500,0xfcfc0000fcfc0000,0xa0a0a0aaaaaaaaa,0xf0f00000ffff0000,0xf0f0f0f0c0c0c0c0,0xaa80aa80aa80aa80,0x4c4c4c4c4c4c4c4c,0x88aa88aa88aa88aa,0xaa00aaaaaa00aaaa,0xcc000000cc0000,0x5544aa880000aa88,0xe0eaeae0e0eaeae,0x11ffff00000000,0xaabbaabbaaaaaaaa,0xfafbf0f3f0f0f0f0,0xaa88aaaaaaaa,0xaaaa5544aaaa5544,0xffffeeffcccccccc,0xe0f0c0c0e0f0c0c,0xffffaa88aaaaaa88,0xa0a0f0e0f0e0f0e0,0xf0f05040f0f05040,0xffffe0e0e0e0e0e0,0xffccffccaa880000,0xaa885544ffcc,0xffeeffccaaaa0000,0xffffffff55440000,0xffff5555eeee4444,0x5555ffff5050f0f0,0x5555f0f05050f0f0,0xaaaa5555aaaa,0xffcc0000aa880000,0x55550000aaaa0000,0xaaaa000055550000,0xf0f0c0c0e0e0c0c0,0x22aaaaaaaaaaaa,0xffcccccccccccccc,0xfffff0f3f0f0f0f0,0xaaaaaa88aaaa,0x555555550000,0x5f4c5f4c5f4c5f4c,0xeeee0000ffff0000,0x5040504050405040,0xa0b0a0b0a0b0a0b0,0xffcc0f0cffcc0f0c,0xfafafafafafa,0xffff0a0a0a0a0a0a,0xffaaffaaffaa,0xf0f0f0ff0f0f0f0,0xf0f0a0a0a0a0a0a0,0xf0f0a0a0a0a0a0a,0xffffffaaffaaffaa,0xffff5555cccc4444,0xf3f3f0f0f0f0f0f0,0xf0fff0f0f0f0f0f0,0x55440000ffcc0000,0xaabb000000330000,0xfafaaaaaaaaaaaaa,0xafafaaaaaaaaaaaa,0xfffffffff0c0f0c0,0xf3f0f3f00000000,0x5555050500000000,0xf5f55555f0f00000,0xffffffffaa88aa88,0xffccffcc0f0c0f0c,0xffccffccffcc0000,0xf5f5555500000000,0x5555f5f500000000,0x5555555500005050,0xaaaa2222aaaa,0x2222aaaa0000aaaa,0xffaaff00ff00ff00,0xccffcccccccccccc,0x1111000011110000,0xffaaffaa00000000,0x3322332233223322,0xaaaa0000,0xffffffff55550000,0xffaaffaaff00ff00,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0fafafafa,0xcccccccc44444444,0x505050500000000,0xffff3333ffff0000,0xff00ff00ffffff00,0xeecc0000eecc0000,0x88ff000088ff0000,0x7700000077000000,0xff77ff00ff77ff00,0x77000000770000,0x8800ff008800ff00,0x88ff888888ff8888,0xddff0000ddff0000,0xddffccccddffcccc,0xbb33aa00bb33aa00,0x33f300f033f300f0,0x7700770077007700,0x2200220022002200,0xaa000000aa000000,0xf000f000f000f00,0x30f000f030f000f0,0xcc000000cc000000,0xf3c0f1e0f3c0,0xaabb557755445544,0xffffaeae0e0eaeae,0xffce0e0e0e0e0e0e,0xffffaeae0e0e0e0e,0x5f5f0e0e0e0e0e0e,0xaebfaebf0e0e0e0e,0xaabbffccaabbffcc,0xffff0e3f0e0e0e0e,0xffffaeaeaeaeaeae,0xffccddccffcc,0xaabbffffaaaa0000,0x5544ffcc0000aa88,0xaa885544ffcc5544,0x5040f0c0f0f0f0f0,0xffffeecceecceecc,0xffff003355440000,0xffeeeeeeeeeeeeee,0x5555aaaa0011aaaa,0xffffeeeeeeffeeee,0xddddeeeecccceeee,0xffcceecceecceecc,0xaaaa5550fffa5550,0xaaaa5050fafa5050,0x5555fafa5050fafa,0xffff4444eeee4444,0x55554444eeeeeeee,0x5577aa880033ffcc,0xaabbffff55445544,0x5555aaaa0011ffee,0xaaaa556655665566,0xddddeeeeeeeeeeee,0x5555eeeeeeeeeeee,0x2222332233223322,0xffcc554400000000,0xeeee4444eeee,0x5f5f4c4c4c4c4c4c,0xddccffcc00000000,0xaa880000ffcc5544,0xffffffffaabb0000,0xfff0aaa0aaa0aaa0,0x5555aaaa5500aaaa,0xccffcceecceeccee,0xffccffccaa88ffcc,0xaa88aa8855445544,0x55550000aaaaaaaa,0xffff5544aaaa0000,0x55440000ffeeaaaa,0xffcc5544ffcc0000,0xffff557700000000,0xa0a0f0e0f0e0f0e,0xaaaaffeeaaaaaaaa,0xaaaa0022aaaaaaaa,0xffffaaaa0a0aaaaa,0xfffcf0f0f0f0f0f0,0xaaaa0000aaaaaa88,0xffffccccccffcccc,0xffff0000aaaf0000,0xaaaa5555aaff5500,0xcccc8888ffffaaaa,0xffffddddcccccccc,0xe0e0e0eeeeeeeee,0xeeeeeeee0e0e0e0e,0xeeee0000eeeeeeee,0xffeeff00ffeeff00,0x1100ff001100ff00,0xfafa5050fafa5050,0xf0f00000a0a00000,0xffff0a0aaaaa0a0a,0xf0f00000a0a0000,0x3333333322220000,0xf5f50000f0f00000,0xffffaaaaff00aa00,0x5577ffff00000000,0x5550fff05550fff0,0xffffaaaaffaaaaaa,0xff00aa00aa00aa,0xfff05550fff05550,0xfff0000000000000,0xffff0000000f0000,0xffff5555f0f05050,0xfffffafaf0f0fafa,0x55440000ffccffcc,0x55555555cccccccc,0x55555555ff00ff00,0xddddddddeeeeeeee,0xff55ff55ffaaffaa,0xfafaaaaaf0f00000,0xbbbbaaaa00000000,0xfff05550fff0,0xaaffaaaa00000000,0xffcc000055440000,0xf1f1f1f1f0f0f0f0,0xe0e0e0e0f0f0f0f0,0xdcdcdcdccccccccc,0xececececfcfcfcfc,0x3311331133003300,0x5555001100000000,0xfcfcfcfcfcfc,0xffffffff00005544,0xffff0000ffff5544,0xf5c45544f5c45544,0x5544f5c45544f5c4,0x55445544f5c4f5c4,0xaabbaaaaffffaaaa,0x554455445544ffcc,0x55445544ffcc5544,0xaaaaaaaaffeeaaaa,0x5555555500005544,0xcccceeeeeeeeeeee,0xfcfccccccccccccc,0xaaaaffffaaaaeeee,0xaaaa0000aaaa2222,0xffff5555ffff4444,0x555500004444,0xaaaa2222aaaa0000,0xaaaaaaaafffafffa,0x5555f5f55500f5f0,0xffff5555ffff5500,0x555500005500,0x5555f0f0f0f0f0f0,0xaaaaf0f0f0f0f0f0,0xc0c0f0f0f0f0f0f0,0xaaaaa0a0a0a0a0a0,0xaaaa0a0a0a0a0a0a,0xff00fff0fff0fff0,0xf000f0f0f0f0f0f0,0xaaaa0a0aaaaa,0xc0c0c0c0f0f0c0c0,0xc0c0c0c0f0f0c0c,0xa0a0a0a0f0f0a0a0,0xfafafafafffffafa,0xa0a0a0a0f0f0a0a,0x5050505000005050,0xffffcccc00000000,0x5f5f5f5f0a0a0a0a,0xf5f5f5f5a0a0a0a0,0xfafafafa,0xf5f50000f5f50000,0xffffffff0a0a0a0a,0xaf8caf8caf8caf8c,0xaaaaaaaaaa00aa00,0xffff505050505050,0xffaaffaa,0xeeeecccc00000000,0xaa880000aa880000,0x3333222233332222,0x5555000050500000,0x55555555f0f0f0f0,0xaaaaaaaaf0f0f0f0,0xffffff00ffaaff00,0xcccc0000eeee0000,0xeeeeccccffffcccc,0xaaaa8888ffffcccc,0x5550555000000000,0xaaa0aaa0aaa0aaa0,0xaaaaa0a0fffff0f0,0xffff0000f0f0,0xa0a0a0a0aaaaaaaa,0xaaaaaa00ffffff00,0x3333330033333300,0xaa00aa00aaaaaaaa,0x3333333333330000,0xccccffffcccccccc,0xf0cffcc0f0cffcc,0xf0c0f0cffccffcc,0x330000ffff0000,0xffcc0000,0x5555505055555050,0xfffff0f000000000,0xffff0000f0f0f0f0,0xffffaaaafafaaaaa,0xf0f0f0f0fffff0f0,0xf0f0f0f00000f0f0,0xffffffff22222222,0xee4cee4cee4cee4c,0xeecccccceecccccc,0xeac0eac0eac0eac0,0xeecceeeeeecceeee,0xffa0ffa0ffa0ffa0,0x2a2a2a2a2a2a2a2a,0xffc0ffc0ffc0ffc0,0xc0f0c0f0c0f0c0f0,0xc0c0f0f0c0c0f0f0,0xaa0aaa0aaa0aaa0a,0xcc0ccc0ccc0ccc0c,0xccc0ccc0ccc0ccc,0xafaaafaaafaaafaa,0xc0c0c0c0c0c0c0c,0xf000f000f000f000,0x70f000f070f000f0,0xd0f0c0c0d0f0c0c0,0xd0f0d0f0d0f0d0f0,0x1030103010301030,0x50f0000050f00000,0x50f0f0f050f0f0f0,0x7755000077550000,0x30f030f030f030f0,0xf8f8f8f8f8f8f8f8,0xcccccc00cccccc,0xcc00cccccc00cccc,0xff000000ff00,0xaebf0e3f0e0e0e0e,0xa0a0f1e0f1e0f1e0,0xaebf0c3f0e0e0c0c,0x5555eeee4455eeee,0xf1c0f1c0f1c0,0x5140f3c05140f3c0,0xddccaa888888aa88,0xf3f3f3f3f1f0f3f0,0xaaaa5050f0f05050,0x55775577aaaaaaaa,0x5577446644664466,0xffff0033aabb0000,0xf3f3f1f0f1f0f1f0,0xf0e0e0e0e0e0e0e,0xf0f0e0e0e0f0e0e,0x3333333311001100,0x22eeeeeeeeeeee,0xeeeeeecceeee,0xfafa5a5afafa,0x5f5f50505a5a5050,0xa0afafa5a5afafa,0x88880000ddccffcc,0x2233ffff00000000,0xffcc5544aa880000,0xffff0033ffff0000,0xffffffcc5544ffcc,0x5544ffccffffffcc,0xaaaa5544ffee,0x5555aaaa4444aaaa,0x5555ffaa5500ffaa,0xffffaaaa55440000,0xf5f55050f0f05050,0xf3f35050f0f05050,0xffffaaaa0033aaaa,0x5550fff05550,0x55445544aa88aa88,0x5577000000220000,0xf3c0f3c0f1e0f1e0,0xffff5555aabb0000,0xaaaaaaaa55445544,0x5577002200220022,0xffffaabb55440000,0xffff5544aabb0000,0xaabbffffaabb0000,0xffff55445544,0x3333110011001100,0x5555445544444444,0xaaaa5555bbbb4444,0xf0f5a5a5a5a5a5a,0x55555050f0f05050,0x5a5a5a5a0f0f5a5a,0x5555ffff4444eeee,0xbbbb1111aaaa0000,0x1111bbbb0000aaaa,0x1111ffff0000aaaa,0xffff5555eeee0000,0x55555555eeeeeeee,0x1100ffcc1100ffcc,0xffccffcc11001100,0xe2e0e2e0e2e0e2e,0x1111f1f10000f0f0,0xeeeee0e0e0e0e0e0,0xffff2222aaaa2222,0xffffa0a0aaaaa0a0,0xb3b3a0a0a0a0a0a0,0xffffa0a0ececa0a0,0xfafa5050fafa,0xffff5050fafa5050,0xffaa5500ffaa,0x55555555ffaaffaa,0xffff00aaaaaa00aa,0xddcc0000ddcc0000,0xddccffcc,0xffccffcc5544ffcc,0xaaa00000fff0fff0,0xff55ffffff00ffaa,0xffffddddeeeecccc,0xffffff55ffaaff00,0xaaaa000000220000,0xaaaa0000fffafff0,0xffffaaaa000f000a,0x5550fff0fff0,0xf3f37373f0f05050,0xaaa0fff0fff0,0xffffaaaaccccaaaa,0xaaaafff0fffa,0x5050f0f05050,0x3333aaaa0000aaaa,0xf0faaaa0000aaaa,0xffaaaa0000aaaa,0xaaa0fff0fff0fff0,0x5577003300000000,0x55550000ffddffcc,0x1111111122222222,0x55005500aa00aa,0xaaaaaaaaffccffcc,0x51515151f0f0f0f0,0xeaeaeaeaf0f0f0f0,0xeeeeaaaaffff0000,0x55555050f0f0f0f0,0xaaaafafaf0f0f0f0,0x11111111aaaaaaaa,0x550055aaaaaaaa,0xdddd0d0dcccc0c0c,0xa5a5a5a5f0f0f0f0,0x3300331133003300,0x3300775533003300,0xe0e0c0c0f0f0c0c0,0xe0e0c0c0f0f0c0c,0x5550fff00000fff0,0xaaaaffffffff0000,0xffdd5555ffcc0000,0x5555ffdd0000ffcc,0x55555555ffccffcc,0xaaa00000fff00000,0x5577000000000000,0xffff0000aa880000,0xaa880000ffff0000,0xaa88aa88ffffaa88,0x5555555550405040,0xffff0000f0c00000,0xffdd555500000000,0x5555555555440000,0x5555ffdd00000000,0x55550000ffdd0000,0xbbaa330033003300,0xf0f05050f0f04040,0x5555f5f54444f4f4,0x5555050544440404,0xf5f55555c4c44444,0x5555f5f54444c4c4,0x5555ffffcccccccc,0xbbbb0000aaaaaaaa,0x1111515100005050,0x5550555000005550,0xfffaaaaaaaaaaaaa,0xfffa0000aaaa0000,0xaaafaaaaffffaaaa,0xaaaa0000fffa0000,0xffffaaaaaaafaaaa,0xaaaafffafffafffa,0xaaa0aaa0fff0aaa0,0xf5f55555f5005500,0xf0faaaa0a0aaaaa,0x5555050555000500,0x5555f5f55500f500,0xaaff0a0faaaa0a0a,0x5555f0f00000f0f0,0xeeeeccccececcccc,0xffaaff00ffa0ff00,0xaaffaaaa0a0f0a0a,0x5555ffffff00ff00,0xaaff0000aaaaaaaa,0xffeeffccffccffcc,0x1100330033003300,0x3322330033003300,0xffff0000fafa0000,0xffff0000afaf0000,0xffff0000ffaa0000,0xf0ff0f0f0f0f0f0,0x5500555055505550,0xaaaaffffffffaaaa,0xe0e0e0e0f0f0e0e0,0xe0e0e0e0f0f0e0e,0xeeee000000000000,0xffffffffeeee0000,0xeeeeffff00000000,0x11110000ffff0000,0xffff000011110000,0xeeeeeeeeeeee0000,0xeeeeeeee0000eeee,0xddddffff00000000,0xdddd000000000000,0xffff000022220000,0x22220000ffff0000,0x7777777722222222,0xf2f22222f2f22222,0xf2f2f2f222222222,0x22222222f2f2f2f2,0x22222222ffff2222,0xa0a00000ffff0000,0x5a5a5a5a5a5a5a5a,0x5f5f5f5f4c4c4c4c,0xb3b3b3b3a0a0a0a0,0x5f5f5f5f5f005f00,0xa0ffa0ffa0a0a0a0,0xa0a0a0a0ffffa0a0,0x50505050fafafafa,0xfafafafa50505050,0xfafa000000000000,0x505ffff00000000,0x5050000ffff0000,0xffff000005050000,0xfafafafafafa0000,0xfafafafa0000fafa,0xfafa0000fafafafa,0xf5f5000000000000,0xffff00000a0a0000,0xa0a0000ffff0000,0xa0a0a0affff0a0a,0xafaf000000000000,0xffff000050500000,0x50500000ffff0000,0xafafafaf8c8c8c8c,0x7373737350505050,0xafafafafaf00af00,0x50ff50ff50505050,0x50505050ffff5050,0xf0affaa0f0affaa,0xffaa0f0affaa0f0a,0xf0a0f0affaaffaa,0xffaaffaa0f0a0f0a,0xffaa000000000000,0x55ffff00000000,0x550000ffff0000,0xffff000000550000,0xffaaffaaffaa0000,0xffaaffaa0000ffaa,0xffaa0000ffaaffaa,0xff55000000000000,0xffff000000aa0000,0xaa0000ffff0000,0x55ff55ff00aa00aa,0xf0fa00aaf0fa00aa,0xf0faf0fa00aa00aa,0xaa00aaf0faf0fa,0xaa00aaffff00aa,0xeeeecccc,0xcccccccceeeecccc,0xf5f5fffff0f0f0f0,0xa0a00000f0f0f0f0,0xaaaa000088880000,0xfafaf0f0aaaa0000,0xaaaa0000fafaf0f0,0xafaf0f0faaaa0000,0xfff0aaa0fff0aaa0,0xffffaaaaf0f0a0a0,0xf0f0a0a0ffffaaaa,0xff00aa00ffffaaaa,0xffffffaaff00ff00,0xfffff5f5f0f0f0f0,0xffffff55ff00ff00,0x3333bbbb0000aaaa,0xf0fafaf0000aaaa,0xffff5555ff005500,0xffaaff0000aaaa,0xddddcccc00000000,0xf1f1f0f0f1f1f0f0,0xe0e0f0f0e0e0f0f0,0xff55ff00ff00ff00,0xccccccccddddcccc,0xaa88ffccaa88ffcc,0xaaaaffff8888cccc,0x4444000055550000,0x5550000055500000,0x505000055550000,0x5555000005050000,0x5050000055550000,0x5500000055550000,0xeeee0000cccc0000,0x55505550fff0fff0,0xffffccccaaaa8888,0xcccc0000dddd0000,0xfff0fff0aaa0aaa0,0xf0fffff0a0aaaaa,0xfffff0f0aaaaa0a0,0xffff0f0faaaa0a0a,0xf0f0f0faaaaaaaa,0xf0f0f0f0aaaaaaaa,0xffffff00aaaaaa00,0x3333000022220000,0xff000000aa0000,0xffccffccddccddcc,0xaa88aa88,0xfff0fff055505550,0xf0f00000fafaaaaa,0x2222000033330000,0xafaf0000ffff0000,0xfafa0000ffff0000,0x5f5f00000f0f0000,0xff550000ff000000,0xccddccddcccccccc,0xffaa0000ffff0000,0x3333111133330000,0xccccddddcccccccc,0xff00ff55ff00ff00,0xfafaf0f0fffff0f0,0x5050f0f00000f0f0,0xffaaff00ffffff00,0xa8a8a8a8fcfcfcfc,0x5555444400000000,0x7777555533330000,0xaaaaaaaacccccccc,0x505555500000000,0x5555505000000000,0x5f5f55550f0f0000,0x5555550000000000,0x55ff555500ff0000,0xaaaaaaaaff00ff00,0x5757575700000000,0xabab0000abab0000,0xabababab00000000,0xfefeaaaafefeaaaa,0x303ffff00000000,0xfefefefeaaaaaaaa,0x3030000ffff0000,0xaaaaaaaafefefefe,0xffff000003030000,0x5577000055770000,0xfaeafaeafaeafaea,0xa2a0a2a0a2a0a2a,0xf3f00000f3f0000,0x22aaaa0022aaaa,0xffffffffffcc0000,0xaaaaffeeaaaaffee,0xaaaa0022aaaa0022,0x220022aaaaaaaa,0x5555777700000000,0xffffeeeeaaaaaaaa,0xaaaaaaaaffffeeee,0x7777555500000000,0x5555555511110000,0xaaaaaaaabbbbaaaa,0xeeeeffffaaaaaaaa,0x5555000077770000,0x5050505040404040,0xa0a0a0a0b0b0b0b0,0xf0fffff0c0ccccc,0xffff0f0fcccc0c0c,0xf0f03030f0f0,0xbbbb0000aaaa,0x7777000055550000,0x5555111155550000,0xf3f33333f0f00000,0x3333f3f30000f0f0,0x555f555f00000000,0xaaaf0000aaaf0000,0x55505550,0xaaafaaaf00000000,0xfffaaaaafffaaaaa,0xfffff00000000,0xfffafffaaaaaaaaa,0xf0000ffff0000,0xfff0fff0fff00000,0xfff0fff00000fff0,0xfff00000fff0fff0,0xfafaaaaa00000000,0x5555555550500000,0xafafffffaaaaaaaa,0xf0fffff0f00ff00,0xf0ff00fff0f00000,0x55555f5f00000000,0xfffffafaaaaaaaaa,0xaaaaaaaafffffafa,0xffffafafaaaaaaaa,0xffff0f0fff000f00,0xfff0ff0000f0f0,0xfffff0f00000f0f0,0xafafaaaa00000000,0x5f5f555500000000,0x5555555505050000,0xfafaffffaaaaaaaa,0xfafa0000aaaa0000,0xf0f0f0f0ffff0000,0xaaaa0000afaf0000,0xaaaa0000a0a00000,0xffaaffaafffafffa,0xaaaa0000fafa0000,0xafaf0000aaaa0000,0xfafaaaaaffffaaaa,0xeeeeeecceeeeeecc,0x555555ff00000000,0xffffffaaaaaaaaaa,0xaaaaaaaaffffffaa,0x55ff555500000000,0x5555555500550000,0xffaaffffaaaaaaaa,0x5050505050005000,0xa0a0a0a0a0f0a0f0,0xaaff0000aaaa,0xeecceecceeeeeeee,0xffaaaaaaffffaaaa,0xfafaf0f0f0f0f0f0,0x3333330033003300,0xeeeeeeeeffffeeee,0x2222222233332222,0xffaaffaaffffffaa,0xaa00aa00ff00aa,0xfafafafaf0f0fafa,0x50505050f0f05050,0x4444444455554444,0xeeeecccceeeeeeee,0xd0d0d0d0d0d0d0d0,0xdddd0000dddd0000,0x2222222200000000,0x22222222,0xf5f5f5f500000000,0xff550000ff550000,0xffffffff00aa00aa,0xff55ff5500000000,0xddddccccddddcccc,0x5050000050500000,0x505000005050000,0x55000000550000,0xa8a8a8a8a8a8a8a8,0xfcfcfcfc00000000,0xfcfcfcfc,0xaaaa8888aaaa8888,0x5555444455554444,0xffffcccc,0xffffffff33330000,0x33330000,0xccccffff00000000,0xaaaaa0a0aaaaa0a0,0xfffff0f0,0xa0a0aaaaa0a0aaaa,0xffffffff0f0f0000,0xf0f0ffff00000000,0xaaaaaaaaa0a0a0a0,0xaaaaaa00aaaaaa00,0x5555550055555500,0xffffff0000000000,0xffffff00,0xffffffff00ff0000,0xff00ffff00000000]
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
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0xbebebebebebebebe
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,7],[0,6])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32,0x80]
def s1_QM:List Nat:=[1,64]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 3 6 2 4 0x555 0xfff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x2828282828282828
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[8,32]
def s2_QM:List Nat:=[1,2,4,16,64,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 63 2 6 64 65 0xfff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0x2c2c2c2c2c2c2c2c
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[4,8,32]
def s3_QM:List Nat:=[1,2,16,64,0x80]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 1 31 3 5 32 0x421 0x7fff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x2e2e2e2e2e2e2e2e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,32]
def s4_QM:List Nat:=[1,16,64,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 0x1111 0xffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_2:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_2:LevelN true s4_T 2 s4_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 0 [0]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T:Nat:=0xacacacacacacacac
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,32,0x80]
def s5_QM:List Nat:=[1,2,16,64]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 0x1111 0xffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 0 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T:Nat:=0x9bf89bf89bf89bf8
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0x5555555555555555,3,[2,3,1],false):=mkSlice (w:=0) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,4,[3,0,1],true):=mkSlice (w:=4) s6_B s2_B s2_L (by decide+kernel)
theorem s6_s_4:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_5:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,4,[2,1,0],true):=mkSlice (w:=8) s6_B s3_B s3_L (by decide+kernel)
theorem s6_s_6:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s6_B s1_B s1_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xf000f000f000f000,3,[0,1],true),(0x5555555555555555,3,[2,3,1],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xff00ff00ff00ff00,4,[2,1,0],true),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
 · exact s6_s_4
 · exact s6_s_5
 · exact s6_s_6
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,6,7,8,9,11,12,15],[0,1,2,10,13,14])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[8,16,32,64,0x80,0x100,0x200,0x800,0x1000,0x8000]
def s6_QM:List Nat:=[1,2,4,0x400,0x2000,0x4000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 7 7 63 10 6 64 0x41041041041041 0xfffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65544,1))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_5:=s6s 4 [0x80f8788f8778ff01f]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 7 [0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide+kernel)
def s6_x_5:=toC16 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5:4=s6_d_5.length:=rfl
def s6_d_6:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_6:LevelN true s6_T 6 s6_d_6:=levelStep_fast (nl:=4) (nx:=s6_x_5) (s6h 2 7 [0]) s6_cfg s6_l_5 s6_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T:Nat:=0x9a9a9a9a9a9a9a9a
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,7],[0,2,5,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,8,16,0x80]
def s7_QM:List Nat:=[1,4,32,64]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 15 4 4 16 0x1111 0xffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [7]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:Nat:=0x1a1a1a1a1a1a1a1a
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s8_B s0_B s0_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,8,16]
def s8_QM:List Nat:=[1,4,32,64,0x80]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 1 31 3 5 32 0x421 0x7fff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in3 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [7]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:Nat:=0xadf8adf8adf8adf8
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0x3333333333333333,4,[2,0,3],false):=mkSlice (w:=0) s9_B s7_B s7_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0xff00ff00ff00ff00,4,[2,1,0],true):=mkSlice (w:=8) s9_B s8_B s8_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0x3333333333333333,4,[2,0,3],false),(0xff00ff00ff00ff00,4,[2,1,0],true)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6,7,8,10,11,13,15],[0,1,2,9,12,14])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,16,32,64,0x80,0x100,0x400,0x800,0x2000,0x8000]
def s9_QM:List Nat:=[1,2,4,0x200,0x1000,0x4000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in4 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_5:=s9s 1 [15]
set_option maxHeartbeats 0 in
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 3 [0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T:Nat:=0x6a6a6a6a6a6a6a6a
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s10_B s0_B s0_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,32,64]
def s10_QM:List Nat:=[1,4,16,0x80]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 15 4 4 16 0x1111 0xffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [7]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0x87aa87aa87aa87aa
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],true):=mkSlice (w:=1) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0xff00ff00ff00ff00,4,[2,0,1],true):=mkSlice (w:=8) s11_B s10_B s10_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s11_B s7_B s7_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],true),(0xff00ff00ff00ff00,4,[2,0,1],true),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,8,9,10,15],[0,2,4,6,11,12,13,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400,0x8000]
def s11_QM:List Nat:=[1,4,16,64,0x800,0x1000,0x2000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 3 3 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_5:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_5:LevelN true s11_T 5 s11_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 3 [0]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T:Nat:=0x1af01af01af01af0
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s12_B s8_B s8_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0x3333333333333333,4,[2,0,3],false):=mkSlice (w:=0) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s12_B s3_B s3_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0x8888888888888888,3,[2,3],false),(0x3333333333333333,4,[2,0,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[16,32,64,0x80,0x200,0x800,0x1000]
def s12_QM:List Nat:=[1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_5:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 4 [0]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T:Nat:=0x88f088f088f088f0
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s13_B s5_B s5_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s13_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:Nat:=0x6e6e6e6e6e6e6e6e
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s14_B s0_B s0_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,4,8,32,64]
def s14_QM:List Nat:=[1,16,0x80]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 7 5 3 8 0x1249 0x7fff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in3 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [7]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T:Nat:=0x99b3ff8099b3ff80
def s15_R:List Nat:=[0,1,2,3,4]
def s15_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0xf0000000f0000000,3,[0,1],true):=mkSlice (w:=28) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0xf0000000f000000,3,[0,1],true):=mkSlice (w:=24) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_3:SliceProp true s15_R s15_T (0xa0a00000a0a0000,3,[1,3],true):=mkSlice (w:=17) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_4:SliceProp true s15_R s15_T (0xf000f000f000f000,4,[4,0,1],true):=mkSlice (w:=12) s15_B s2_B s2_L (by decide+kernel)
theorem s15_s_5:SliceProp true s15_R s15_T (0x3030303030303030,4,[3,4,0],false):=mkSlice (w:=4) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_6:SliceProp true s15_R s15_T (0x202020202020202,3,[3,4],false):=mkSlice (w:=1) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_7:SliceProp true s15_R s15_T (0x505050505050505,3,[3,4,1],false):=mkSlice (w:=0) s15_B s4_B s4_L (by decide+kernel)
theorem s15_s_8:SliceProp true s15_R s15_T (0xaaaa0000aaaa0000,4,[3,2,1],true):=mkSlice (w:=17) s15_B s8_B s8_L (by decide+kernel)
theorem s15_s_9:SliceProp true s15_R s15_T (0xff00ff00ff00ff,4,[0,2,4,1],false):=mkSlice (w:=0) s15_B s13_B s13_L (by decide+kernel)
theorem s15_s_10:SliceProp true s15_R s15_T (0xaa00aa00aa00aa,3,[2,4,1],false):=mkSlice (w:=1) s15_B s5_B s5_L (by decide+kernel)
theorem s15_s_11:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s15_B s9_B s9_L (by decide+kernel)
theorem s15_s_12:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,6,[3,0,1,4],false):=mkSlice (w:=0) s15_B s11_B s11_L (by decide+kernel)
theorem s15_s_13:SliceProp true s15_R s15_T (0x303030303030303,4,[3,4,0],false):=mkSlice (w:=0) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_14:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false):=mkSlice (w:=4) s15_B s6_B s6_L (by decide+kernel)
theorem s15_s_15:SliceProp true s15_R s15_T (0xffff0000ffff0000,6,[3,2,1,0],true):=mkSlice (w:=16) s15_B s12_B s12_L (by decide+kernel)
theorem s15_s_16:SliceProp true s15_R s15_T (0xa0a0a0a0a0a0a0a,4,[3,1,4],false):=mkSlice (w:=1) s15_B s7_B s7_L (by decide+kernel)
theorem s15_s_17:SliceProp true s15_R s15_T (0x5050505050505050,3,[3,4,1],false):=mkSlice (w:=4) s15_B s4_B s4_L (by decide+kernel)
theorem s15_s_18:SliceProp true s15_R s15_T (0xf000f000f000f0,3,[0,4,1],false):=mkSlice (w:=4) s15_B s5_B s5_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0xf0000000f0000000,3,[0,1],true),(0xf0000000f000000,3,[0,1],true),(0xa0a00000a0a0000,3,[1,3],true),(0xf000f000f000f000,4,[4,0,1],true),(0x3030303030303030,4,[3,4,0],false),(0x202020202020202,3,[3,4],false),(0x505050505050505,3,[3,4,1],false),(0xaaaa0000aaaa0000,4,[3,2,1],true),(0xff00ff00ff00ff,4,[0,2,4,1],false),(0xaa00aa00aa00aa,3,[2,4,1],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[3,0,1,4],false),(0x303030303030303,4,[3,4,0],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xffff0000ffff0000,6,[3,2,1,0],true),(0xa0a0a0a0a0a0a0a,4,[3,1,4],false),(0x5050505050505050,3,[3,4,1],false),(0xf000f000f000f0,3,[0,4,1],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact s15_s_17
 · exact s15_s_18
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(14,[(3,1,2)]),(14,[(3,1,3)]),(14,[(0,0,2)]),(16,[]),(17,[]),(14,[(0,0,3)]),(18,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[7,8,9,10,11,12,13,14,15,16,17,20,21,23,24,27,28,31],[0,1,2,3,4,5,6,18,19,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x800000,0x1000000,0x8000000,0x10000000,0x80000000]
def s15_QM:List Nat:=[1,2,4,8,16,32,64,0x40000,0x80000,0x400000,0x2000000,0x4000000,0x20000000,0x40000000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 23 23 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65539,7) else (55,7)) else (65536,6)) else (bif bt v 5 then (54,6) else (45,6))) else (bif bt v 4 then (bif bt v 5 then (32,6) else (24,6)) else (bif bt v 5 then (15,6) else (13,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (11,6) else (10,6)) else (bif bt v 5 then (3,6) else (1,6))) else (bif bt v 4 then (14,5) else (8,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (6,5) else (2,5)) else (12,4)) else (bif bt v 3 then (9,4) else (7,4)))) else (bif bt v 1 then (bif bt v 2 then (65544,3) else (65542,3)) else (bif bt v 2 then (65541,3) else (65537,3))))
def s15s:=Packed.states g_in5 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 5 [0xb02c4b0cb87ca1625c,0xd2b28779682c461731,0x1693452]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 23 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide+kernel)
def s15_x_4:=toC16 s15_d_4
set_option maxHeartbeats 0 in
theorem s15_n_4:5=s15_d_4.length:=rfl
def s15_d_5:=s15s 36 [0x5b93c32c4a49e7ce3f,0x62524f1293e9278948,0xf789493c4a4fb49e7d,0x816230a5e1690b12e1,0x63987ecf81de16398f,0xfcfc47e19616398da1,0xb3368fee60b33e1f98,0x8e5a0ef3472d065e60,0x9dc5e1690efe07a086,0xc7e7ca3f169cc5d16,0x85cc4f3f51fab38fcb,0x7fc213cfdc7ead23b1,0x1ffcc4f3451d1a28ec,0xb3f9cc5b0cb231cc67,0x15ac7e7f23]
set_option maxHeartbeats 0 in
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nl:=5) (nx:=s15_x_4) (s15h 21 23 [0xe704045c2f85b18894,0x220648a]) s15_cfg s15_l_4 s15_n_4 rfl (by decide+kernel)
def s15_x_5:=toC16 s15_d_5
set_option maxHeartbeats 0 in
theorem s15_n_5:36=s15_d_5.length:=rfl
abbrev s15L6:=LevelN true s15_T 6
theorem s15g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s15_T 5 23 23 36 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s15_PM s15_QM s15_C16 s15_K16 s15_t.perms s15_x_5 Wp hs=true):s15L6 Wp:=levelStep_fast (nl:=36) (nx:=s15_x_5) hs s15_cfg s15_l_5 s15_n_5 rfl h
def s15d6_0:=s15s 40 [0x2f0948bc4a47e7f63f,0x1cc5d081625e0ef0b1,0x2c42dcbe1961625f0b,0xcc1665d1fb1f9fe8fc,0xec2cc2dcbe1961665f,0x5a0efe05a56d1d9a38,0xcbfc3316f8102d84e0,0xef1a72d8b48fc5a43b,0x28fc3bc614be7fe3f0,0xb0efcc5f2330ef2d8c,0x10817c9fc7e1de1aa5,0x919902dab88ed5bc76,0xc59233cc5b1112332c,0xfb87db87e58a3f233c,0xb1c5]
set_option maxHeartbeats 0 in
theorem s15l6_0:s15L6 s15d6_0:=s15g6 (s15h 82 23 [0xbc8dc08c61d87d2247,0xc24d049d2206a08082,0x245c083d9182061653,0xd20a4f125d6323bba,0x73d1ee51e34f23c481,0x1b99a04]) (by decide+kernel)
def s15d6_1:=s15s 21 [0xcb247eae640b66923f,0xf3102f8ff8fc7fc817,0x61fb2f9408fc806a96,0x5cc5b1fd1f8fee62fe,0x3f231cc5fcc5925f57,0x6197989f98354b6462,0x63f34b1fabc8ed5dc7,89]
set_option maxHeartbeats 0 in
theorem s15l6_1:s15L6 s15d6_1:=s15g6 (s15h 34 51 [0x491f5d9be6f033fdb1,0x1c3edbf99be46be82,0x403a7fbb08a7e01cbe,0x2dac]) (by decide+kernel)
def s15_d_6:=(s15d6_0 ++ s15d6_1)
theorem s15_l_6:s15L6 s15_d_6:=(LevelN_append s15l6_0 s15l6_1)
def s15_x_6:=toC16 s15_d_6
set_option maxHeartbeats 0 in
theorem s15_n_6:61=s15_d_6.length:=by decide+kernel
def s15_d_7:=s15s 16 [0x78ff80ec2cc7e1623f,0x7e4663b083f1371f87,0xf901f9428fc00fca0c,0x32c7e1aa3bcc3f1111,0x5b8fc]
set_option maxHeartbeats 0 in
theorem s15_l_7:LevelN true s15_T 7 s15_d_7:=levelStep_fast (nl:=61) (nx:=s15_x_6) (s15h 145 23 [0x18e8cb303038da7135,0xc4a832b24ecddde598,0xa3b1e93c84c6f65562,0xb0283cb21847eedee6,0x5de1c16a92cf6689d6,0x42f4d0d9f52279aaad,0xfc6d9a36a1ac589769,0x814385b703f49c6c85,0x13c4912c535315216a,0x7d767967d309a28867,0xb328411ebd34473256,0x609aac]) s15_cfg s15_l_6 s15_n_6 rfl (by decide+kernel)
def s15_x_7:=toC16 s15_d_7
set_option maxHeartbeats 0 in
theorem s15_n_7:16=s15_d_7.length:=rfl
def s15_d_8:=s15s 1 [31]
set_option maxHeartbeats 0 in
theorem s15_l_8:LevelN true s15_T 8 s15_d_8:=levelStep_fast (nl:=16) (nx:=s15_x_7) (s15h 14 23 [0x6db69c69851d8]) s15_cfg s15_l_7 s15_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T:Nat:=0xacf8acf8acf8acf8
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s16_B s1_B s1_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s16_B s5_B s5_L (by decide+kernel)
theorem s16_s_3:SliceProp true s16_R s16_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s16_B s3_B s3_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
 · exact s16_s_3
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s16_QM:List Nat:=[1,2,4,0x100,0x200,0x1000,0x4000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 2 [0x57d1e57b1d]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
def s16_x_3:=toC16 s16_d_3
set_option maxHeartbeats 0 in
theorem s16_n_3:2=s16_d_3.length:=rfl
def s16_d_4:=s16s 3 [0x4011f5811f57f1d]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=2) (nx:=s16_x_3) (s16h 1 4 [1]) s16_cfg s16_l_3 s16_n_3 rfl (by decide+kernel)
def s16_x_4:=toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4:3=s16_d_4.length:=rfl
def s16_d_5:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nl:=3) (nx:=s16_x_4) (s16h 2 4 [1]) s16_cfg s16_l_4 s16_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T:Nat:=0x98b098b098b098b0
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s17_B s5_B s5_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf000f000f000f000,3,[0,1],true),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[16,32,0x80,0x800,0x1000,0x8000]
def s17_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x2000,0x4000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 2 2 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 2 [0xef1a7230ef0b126]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 2 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
def s17_x_3:=toC16 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3:2=s17_d_3.length:=rfl
def s17_d_4:=s17s 3 [0xef170b31f0b11f]
set_option maxHeartbeats 0 in
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nl:=2) (nx:=s17_x_3) (s17h 2 2 [14]) s17_cfg s17_l_3 s17_n_3 rfl (by decide+kernel)
def s17_x_4:=toC16 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4:3=s17_d_4.length:=rfl
def s17_d_5:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nl:=3) (nx:=s17_x_4) (s17h 2 2 [2]) s17_cfg s17_l_4 s17_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T:Nat:=0xaca0aca0aca0aca
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s18_B s4_B s4_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,64,0x80,0x200,0x800]
def s18_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0x88a088a088a088a0
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
def s19_Z:List SliceD:=[]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=fun _ h=>by cases h
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide+kernel)
def s19_PM:List Nat:=[32,0x80,0x800,0x8000]
def s19_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [15]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 0 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:Nat:=0x9898989898989898
def s20_R:List Nat:=[0,1,2]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s20_B s0_B s0_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[8,16,0x80]
def s20_QM:List Nat:=[1,2,4,32,64]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 31 3 5 32 0x421 0x7fff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in3 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [7]
set_option maxHeartbeats 0 in
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T:Nat:=0x98b0ff8098b0ff80
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xf0000000f0000000,3,[0,1],true):=mkSlice (w:=28) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s21_B s20_B s20_L (by decide+kernel)
theorem s21_s_3:SliceProp true s21_R s21_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s21_B s3_B s3_L (by decide+kernel)
theorem s21_s_4:SliceProp true s21_R s21_T (0x1111111111111111,3,[2,3,4],false):=mkSlice (w:=0) s21_B s5_B s5_L (by decide+kernel)
theorem s21_s_5:SliceProp true s21_R s21_T (0x3030303030303030,4,[3,4,0],false):=mkSlice (w:=4) s21_B s14_B s14_L (by decide+kernel)
theorem s21_s_6:SliceProp true s21_R s21_T (0xff00ff00ff00ff,4,[2,0,4,1],false):=mkSlice (w:=0) s21_B s19_B s19_L (by decide+kernel)
theorem s21_s_7:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s21_B s16_B s16_L (by decide+kernel)
theorem s21_s_8:SliceProp true s21_R s21_T (0x5555555555555555,4,[3,2,4,1],false):=mkSlice (w:=0) s21_B s18_B s18_L (by decide+kernel)
theorem s21_s_9:SliceProp true s21_R s21_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s21_B s17_B s17_L (by decide+kernel)
theorem s21_s_10:SliceProp true s21_R s21_T (0x5050505050505050,3,[3,4,1],false):=mkSlice (w:=4) s21_B s4_B s4_L (by decide+kernel)
theorem s21_s_11:SliceProp true s21_R s21_T (0xf000f000f000f0,3,[0,4,1],false):=mkSlice (w:=4) s21_B s5_B s5_L (by decide+kernel)
theorem s21_s_12:SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false):=mkSlice (w:=4) s21_B s6_B s6_L (by decide+kernel)
theorem s21_s_13:SliceProp true s21_R s21_T (0xaaaa0000aaaa0000,3,[1,2,3],false):=mkSlice (w:=17) s21_B s5_B s5_L (by decide+kernel)
theorem s21_s_14:SliceProp true s21_R s21_T (0xf000f000f000f000,4,[4,0,1],true):=mkSlice (w:=12) s21_B s2_B s2_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0xf0000000f0000000,3,[0,1],true),(0xff000000ff000000,4,[0,1,2],false),(0x2222222222222222,4,[2,3,4],false),(0x1111111111111111,3,[2,3,4],false),(0x3030303030303030,4,[3,4,0],false),(0xff00ff00ff00ff,4,[2,0,4,1],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x5555555555555555,4,[3,2,4,1],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5050505050505050,3,[3,4,1],false),(0xf000f000f000f0,3,[0,4,1],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xaaaa0000aaaa0000,3,[1,2,3],false),(0xf000f000f000f000,4,[4,0,1],true)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
 · exact s21_s_3
 · exact s21_s_4
 · exact s21_s_5
 · exact s21_s_6
 · exact s21_s_7
 · exact s21_s_8
 · exact s21_s_9
 · exact s21_s_10
 · exact s21_s_11
 · exact s21_s_12
 · exact s21_s_13
 · exact s21_s_14
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(9,[(0,0,1)]),(12,[]),(12,[(3,1,2)]),(13,[]),(12,[(0,0,2)]),(9,[(2,0,1)]),(12,[(3,1,3)]),(12,[(0,0,3)]),(7,[(2,1,2)]),(7,[(3,2,3)]),(14,[]),(9,[(0,0,3)]),(9,[(0,0,1),(0,0,3)]),(9,[(0,0,3),(3,4,2)]),(7,[(0,2,3)]),(7,[(3,2,3),(1,4,0)])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[7,8,9,10,11,12,13,14,15,20,21,23,27,28,31],[0,1,2,3,4,5,6,16,17,18,19,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x800000,0x8000000,0x10000000,0x80000000]
def s21_QM:List Nat:=[1,2,4,8,16,32,64,0x10000,0x20000,0x40000,0x80000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 28 28 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (38,6) else (37,6)) else (bif bt v 5 then (36,6) else (31,6))) else (bif bt v 4 then (bif bt v 5 then (30,6) else (29,6)) else (bif bt v 5 then (24,6) else (14,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (10,6)) else (15,5)) else (bif bt v 4 then (9,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (8,4)) else (bif bt v 3 then (6,4) else (4,4)))) else (bif bt v 1 then (bif bt v 2 then (65544,3) else (65542,3)) else (65537,2)))
def s21s:=Packed.states g_in5 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 5 [0xe02c4b0cb8252b064b,0x2c461731b02c469f31,0x2c28ec]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 28 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide+kernel)
def s21_x_4:=toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4:5=s21_d_4.length:=rfl
def s21_d_5:=s21s 36 [0x5b93c32c4a49e7ce3f,0x62524f1293e9278948,0xf789493c4a4fb49e7d,0xc16234e5a1690b12e1,0x83bc2c731f02c4614b,0x858e61fb3e05886f97,0xe3b3f11f865858e636,0x47f730599f0fcc7eb0,0xfc5a7317432f30599b,0xeb125b1851a72d9618,0xc69f316c69d62cb634,0xf185cc4f3f51fac68e,0xc7e1fa3f3840ba7ee3,0x9f320196c7ff313d63,0x2018ec32c8c731]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=5) (nx:=s21_x_4) (s21h 25 28 [0x5d673f75c5c6c13b55,0x53e41de55b]) s21_cfg s21_l_4 s21_n_4 rfl (by decide+kernel)
def s21_x_5:=toC16 s21_d_5
set_option maxHeartbeats 0 in
theorem s21_n_5:36=s21_d_5.length:=rfl
abbrev s21L6:=LevelN true s21_T 6
theorem s21g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s21_T 5 28 28 36 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s21_PM s21_QM s21_C16 s21_K16 s21_t.perms s21_x_5 Wp hs=true):s21L6 Wp:=levelStep_fast (nl:=36) (nx:=s21_x_5) hs s21_cfg s21_l_5 s21_n_5 rfl h
def s21d6_0:=s21s 40 [0x2f0948bc4a47e7f63f,0x1cc5d081625e0ef0b1,0x2c42dcbe1961625f0b,0xcc1665d1fb1f9fe8fc,0xfc2cc2dcbe1961665f,0xe34e3b0ef1a72d8b48,0x1851f8778c297cffc7,0x7e707e4fe3f0efcc5f,0x28fd6447610817c37c,0x5f2c717ee1f6e1f96,0x817cb247e6923f3492,0x8ff3102f8ff8fc7fc,0x1f8fee62fe61fb2f94,0xcc5925f1fd]
set_option maxHeartbeats 0 in
theorem s21l6_0:s21L6 s21d6_0:=s21g6 (s21h 100 28 [0xdfe2fb067d84dbb249,0xaa75691c3ba81aabc9,0xf57e6cc205bd237aa1,0x1a28faa14da4a68249,0x26a4582857e3a9b3b3,0xe436459950644756ab,0x121b23faa512a]) (by decide+kernel)
def s21d6_1:=s21s 5 [0x97989e4623f231cc5f,0x1658fcd2c7e1]
set_option maxHeartbeats 0 in
theorem s21l6_1:s21L6 s21d6_1:=s21g6 (s21h 11 61 [0x2a442451643a4ae9]) (by decide+kernel)
def s21_d_6:=(s21d6_0 ++ s21d6_1)
theorem s21_l_6:s21L6 s21_d_6:=(LevelN_append s21l6_0 s21l6_1)
def s21_x_6:=toC16 s21_d_6
set_option maxHeartbeats 0 in
theorem s21_n_6:45=s21_d_6.length:=by decide+kernel
def s21_d_7:=s21s 13 [0x1f8778fc2cc7e1623f,0x7e007e5063f083f137,0xfe61f8888fc80fca14,0x16e3f0cb1]
set_option maxHeartbeats 0 in
theorem s21_l_7:LevelN true s21_T 7 s21_d_7:=levelStep_fast (nl:=45) (nx:=s21_x_6) (s21h 81 28 [0x3632af042c8dbbdb4c,0x74f27c1066112790cf,0x26531823e86492f42d,0x27ab4c3ebe498e330e,0x3eccb2fd22d1a3059f,0x92ac1b7a691f4b1244,0x10266]) s21_cfg s21_l_6 s21_n_6 rfl (by decide+kernel)
def s21_x_7:=toC16 s21_d_7
set_option maxHeartbeats 0 in
theorem s21_n_7:13=s21_d_7.length:=rfl
def s21_d_8:=s21s 1 [31]
set_option maxHeartbeats 0 in
theorem s21_l_8:LevelN true s21_T 8 s21_d_8:=levelStep_fast (nl:=13) (nx:=s21_x_7) (s21h 11 28 [0x1b6d331040c]) s21_cfg s21_l_7 s21_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T:Nat:=0x606060606060606
def s22_R:List Nat:=[0,1,2]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s22_B s0_B s0_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,2],[0,3,4,5,6,7])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,4]
def s22_QM:List Nat:=[1,8,16,32,64,0x80]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 63 2 6 64 65 0xfff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in3 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [7]
set_option maxHeartbeats 0 in
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T:Nat:=0x3e3e3e3e3e3e3e3e
def s23_R:List Nat:=[0,1,2]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s23_B s0_B s0_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[2,4,8,16,32]
def s23_QM:List Nat:=[1,64,0x80]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 7 5 3 8 0x1249 0x7fff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in3 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [7]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T:Nat:=0x889a889a889a889a
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s24_B s22_B s22_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s24_B s7_B s7_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,4,[3,0,1],true):=mkSlice (w:=4) s24_B s23_B s23_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,7,11,15],[0,2,5,6,8,9,10,12,13,14])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,16,0x80,0x800,0x8000]
def s24_QM:List Nat:=[1,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_5:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 3 [0]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:Nat:=0x6e006e006e006e
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s25_B s14_B s14_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,4,8,32,64]
def s25_QM:List Nat:=[1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T:Nat:=0x2e002e002e002e
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
def s26_Z:List SliceD:=[]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=fun _ h=>by cases h
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide+kernel)
def s26_PM:List Nat:=[2,4,8,32]
def s26_QM:List Nat:=[1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 0 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T:Nat:=0x808087aa808087aa
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,8,12),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xaa00aa00aa00aa00,4,[4,1,2],true):=mkSlice (w:=9) s27_B s23_B s23_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xaaaa0000aaaa,4,[3,1,2],true):=mkSlice (w:=1) s27_B s2_B s2_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s27_B s24_B s24_L (by decide+kernel)
theorem s27_s_3:SliceProp true s27_R s27_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s27_B s22_B s22_L (by decide+kernel)
theorem s27_s_4:SliceProp true s27_R s27_T (0xf0f00000f0f,4,[0,3,1],false):=mkSlice (w:=0) s27_B s14_B s14_L (by decide+kernel)
theorem s27_s_5:SliceProp true s27_R s27_T (0xffff0000ffff,6,[0,1,2,3],false):=mkSlice (w:=0) s27_B s11_B s11_L (by decide+kernel)
theorem s27_s_6:SliceProp true s27_R s27_T (0xcc00cc00cc00cc00,4,[4,0,2],true):=mkSlice (w:=10) s27_B s23_B s23_L (by decide+kernel)
theorem s27_s_7:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,5,[0,3,1,4],false):=mkSlice (w:=0) s27_B s25_B s25_L (by decide+kernel)
theorem s27_s_8:SliceProp true s27_R s27_T (0x3333333333333333,4,[0,3,2,4],false):=mkSlice (w:=0) s27_B s26_B s26_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xaa00aa00aa00aa00,4,[4,1,2],true),(0xaaaa0000aaaa,4,[3,1,2],true),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xf0f00000f0f,4,[0,3,1],false),(0xffff0000ffff,6,[0,1,2,3],false),(0xcc00cc00cc00cc00,4,[4,0,2],true),(0xf0f0f0f0f0f0f0f,5,[0,3,1,4],false),(0x3333333333333333,4,[0,3,2,4],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
 · exact s27_s_3
 · exact s27_s_4
 · exact s27_s_5
 · exact s27_s_6
 · exact s27_s_7
 · exact s27_s_8
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,7,8,9,10,15,23,31],[0,2,4,6,11,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400,0x8000,0x800000,0x80000000]
def s27_QM:List Nat:=[1,4,16,64,0x800,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 9 9 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65537,2)) else (65541,1))
def s27s:=Packed.states g_in5 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_5:=s27s 1 [0xb261625d]
set_option maxHeartbeats 0 in
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 9 [0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide+kernel)
def s27_x_5:=toC16 s27_d_5
set_option maxHeartbeats 0 in
theorem s27_n_5:1=s27_d_5.length:=rfl
def s27_d_6:=s27s 3 [0x2008fc6a47e1623d]
set_option maxHeartbeats 0 in
theorem s27_l_6:LevelN true s27_T 6 s27_d_6:=levelStep_fast (nl:=1) (nx:=s27_x_5) (s27h 4 9 [0xa809]) s27_cfg s27_l_5 s27_n_5 rfl (by decide+kernel)
def s27_x_6:=toC16 s27_d_6
set_option maxHeartbeats 0 in
theorem s27_n_6:3=s27_d_6.length:=rfl
def s27_d_7:=s27s 1 [31]
set_option maxHeartbeats 0 in
theorem s27_l_7:LevelN true s27_T 7 s27_d_7:=levelStep_fast (nl:=3) (nx:=s27_x_6) (s27h 3 9 [0xc7]) s27_cfg s27_l_6 s27_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T:Nat:=0x3ceff0a03ceff0a
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,16,18),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s28_B s23_B s23_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s28_B s8_B s8_L (by decide+kernel)
theorem s28_s_3:SliceProp true s28_R s28_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s28_B s23_B s23_L (by decide+kernel)
theorem s28_s_4:SliceProp true s28_R s28_T (0x8080808080808080,3,[3,4],false):=mkSlice (w:=7) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_5:SliceProp true s28_R s28_T (0x8888888888888888,4,[3,4,2],true):=mkSlice (w:=3) s28_B s20_B s20_L (by decide+kernel)
theorem s28_s_6:SliceProp true s28_R s28_T (0x404040404040404,3,[3,4],false):=mkSlice (w:=2) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_7:SliceProp true s28_R s28_T (0xaaaaaaaaaaaaaaaa,6,[4,3,2,1],true):=mkSlice (w:=1) s28_B s17_B s17_L (by decide+kernel)
theorem s28_s_8:SliceProp true s28_R s28_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s28_B s12_B s12_L (by decide+kernel)
def s28_Z:List SliceD:=[(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x505000005050000,3,[1,3],false),(0x5555000055550000,4,[1,2,3],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x8080808080808080,3,[3,4],false),(0x8888888888888888,4,[3,4,2],true),(0x404040404040404,3,[3,4],false),(0xaaaaaaaaaaaaaaaa,6,[4,3,2,1],true),(0x5555555555555555,6,[1,2,3,4],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s28_s_0
 · exact s28_s_1
 · exact s28_s_2
 · exact s28_s_3
 · exact s28_s_4
 · exact s28_s_5
 · exact s28_s_6
 · exact s28_s_7
 · exact s28_s_8
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(7,[(0,0,3)]),(7,[(0,0,1)]),(7,[(0,0,1),(0,0,3)]),(7,[(2,0,1)])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,3,8,9,10,11,12,13,14,15,17,18,19,22,23,24,25],[0,2,4,5,6,7,16,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,8,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s28_QM:List Nat:=[1,4,16,32,64,0x80,0x10000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 13 13 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65539,6) else (19,6)) else (bif bt v 5 then (16,6) else (6,6))) else (bif bt v 4 then (65542,5) else (30,5))) else (bif bt v 3 then (bif bt v 4 then (17,5) else (14,5)) else (65541,4))) else (bif bt v 2 then (bif bt v 3 then (13,4) else (7,4)) else (65544,3))) else (bif bt v 1 then (bif bt v 2 then (5,3) else (4,3)) else (65537,2)))
def s28s:=Packed.states g_in5 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [0x46a19650e61]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 13 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
def s28_x_3:=toC16 s28_d_3
set_option maxHeartbeats 0 in
theorem s28_n_3:1=s28_d_3.length:=rfl
def s28_d_4:=s28s 8 [0x1cb1c4449a22258a4d,0xa592352872c91a8659,0x9432ca1c444d250e69,0x1112813291a8658889,0xcb]
set_option maxHeartbeats 0 in
theorem s28_l_4:LevelN true s28_T 4 s28_d_4:=levelStep_fast (nl:=1) (nx:=s28_x_3) (s28h 2 13 [0xfc]) s28_cfg s28_l_3 s28_n_3 rfl (by decide+kernel)
def s28_x_4:=toC16 s28_d_4
set_option maxHeartbeats 0 in
theorem s28_n_4:8=s28_d_4.length:=rfl
def s28_d_5:=s28s 19 [0x628fd0147e50650a5d,0x1c7e69a3f1112832e9,0x23f2351f888942974b,0x4388896432c4449e50,0xa46a2225d1114052e9,0x26888940974444d34b,0x2c2dc9eb2a3f0cb111,0x2cb8fc3]
set_option maxHeartbeats 0 in
theorem s28_l_5:LevelN true s28_T 5 s28_d_5:=levelStep_fast (nl:=8) (nx:=s28_x_4) (s28h 35 13 [0xac1406a2a58975612a,0x6f91c99b6b58bf6]) s28_cfg s28_l_4 s28_n_4 rfl (by decide+kernel)
def s28_x_5:=toC16 s28_d_5
set_option maxHeartbeats 0 in
theorem s28_n_5:19=s28_d_5.length:=rfl
def s28_d_6:=s28s 7 [0x1e8888fca147e5063f,0x2dc7e1963fcc3d111]
set_option maxHeartbeats 0 in
theorem s28_l_6:LevelN true s28_T 6 s28_d_6:=levelStep_fast (nl:=19) (nx:=s28_x_5) (s28h 39 13 [0xde6c5ac69e771a507e,0x6704dcc592be24e98f,0xe4ee73]) s28_cfg s28_l_5 s28_n_5 rfl (by decide+kernel)
def s28_x_6:=toC16 s28_d_6
set_option maxHeartbeats 0 in
theorem s28_n_6:7=s28_d_6.length:=rfl
def s28_d_7:=s28s 1 [31]
set_option maxHeartbeats 0 in
theorem s28_l_7:LevelN true s28_T 7 s28_d_7:=levelStep_fast (nl:=7) (nx:=s28_x_6) (s28h 7 13 [0xa09435]) s28_cfg s28_l_6 s28_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T:Nat:=0x3ac03ac03ac03ac
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xa0a0a0a0a0a0a0a,3,[1,3],false):=mkSlice (w:=1) s29_B s0_B s0_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s29_B s3_B s3_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0x5555555555555555,4,[1,3,2],false):=mkSlice (w:=0) s29_B s22_B s22_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a,3,[1,3],false),(0x3333333333333333,4,[0,3,2],false),(0x5555555555555555,4,[1,3,2],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,7,8,9],[0,1,4,6,10,11,12,13,14,15])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[4,8,32,0x80,0x100,0x200]
def s29_QM:List Nat:=[1,2,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_5:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 3 [0]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x1e1e1e1e1e1e1e1e
def s30_R:List Nat:=[0,1,2]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s30_B s0_B s0_L (by decide+kernel)
def s30_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,4,8,16]
def s30_QM:List Nat:=[1,32,64,0x80]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 15 4 4 16 0x1111 0xffff s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in3 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_3:=s30s 1 [7]
set_option maxHeartbeats 0 in
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T:Nat:=0xaaafccd8aaafccd8
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s31_B s30_B s30_L (by decide+kernel)
theorem s31_s_1:SliceProp true s31_R s31_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s31_B s29_B s29_L (by decide+kernel)
theorem s31_s_2:SliceProp true s31_R s31_T (0x3333333333333333,6,[4,0,2,3],false):=mkSlice (w:=0) s31_B s24_B s24_L (by decide+kernel)
theorem s31_s_3:SliceProp true s31_R s31_T (0xcc00cc00cc00cc,4,[0,2,4],false):=mkSlice (w:=2) s31_B s1_B s1_L (by decide+kernel)
theorem s31_s_4:SliceProp true s31_R s31_T (0xff00ff00ff00ff,6,[0,1,4,2],false):=mkSlice (w:=0) s31_B s9_B s9_L (by decide+kernel)
theorem s31_s_5:SliceProp true s31_R s31_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s31_B s1_B s1_L (by decide+kernel)
theorem s31_s_6:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false):=mkSlice (w:=0) s31_B s16_B s16_L (by decide+kernel)
def s31_Z:List SliceD:=[(0x4444444444444444,4,[2,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0x3333333333333333,6,[4,0,2,3],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xff00ff00ff00ff,6,[0,1,4,2],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s31_s_0
 · exact s31_s_1
 · exact s31_s_2
 · exact s31_s_3
 · exact s31_s_4
 · exact s31_s_5
 · exact s31_s_6
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[3,4,6,7,10,11,14,15,16,17,18,19,21,23,25,27,29,31],[0,1,2,5,8,9,12,13,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[8,16,64,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s31_QM:List Nat:=[1,2,4,32,0x100,0x200,0x1000,0x2000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 7 7 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s31s:=Packed.states g_in5 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_6:=s31s 1 [0x46e3d]
set_option maxHeartbeats 0 in
theorem s31_l_6:LevelN true s31_T 6 s31_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s31h 2 7 [0x123]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide+kernel)
def s31_x_6:=toC16 s31_d_6
set_option maxHeartbeats 0 in
theorem s31_n_6:1=s31_d_6.length:=rfl
def s31_d_7:=s31s 1 [31]
set_option maxHeartbeats 0 in
theorem s31_l_7:LevelN true s31_T 7 s31_d_7:=levelStep_fast (nl:=1) (nx:=s31_x_6) (s31h 3 7 [0xce]) s31_cfg s31_l_6 s31_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T:Nat:=0xff20ff20ff20ff2
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s32_B s23_B s23_L (by decide+kernel)
def s32_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[2,16,32,64,0x80,0x100,0x200,0x400,0x800]
def s32_QM:List Nat:=[1,4,8,0x1000,0x2000,0x4000,0x8000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0xaa20aa20aa20aa2
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s33_B s2_B s2_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[2,32,0x80,0x200,0x800]
def s33_QM:List Nat:=[1,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T:Nat:=0xee00ee00ee00ee0
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s34_B s2_B s2_L (by decide+kernel)
def s34_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[32,64,0x80,0x200,0x400,0x800]
def s34_QM:List Nat:=[1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 1 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T:Nat:=0xeea0eea0eea0eea
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s35_B s23_B s23_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[2,8,32,64,0x80,0x200,0x400,0x800]
def s35_QM:List Nat:=[1,4,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_4:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 1 [0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T:Nat:=0xeeee0a00eeee0a
def s36_R:List Nat:=[0,1,2,3,4]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0x2222222222222222,4,[3,4,2],true):=mkSlice (w:=1) s36_B s20_B s20_L (by decide+kernel)
theorem s36_s_1:SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false):=mkSlice (w:=0) s36_B s35_B s35_L (by decide+kernel)
theorem s36_s_2:SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false):=mkSlice (w:=4) s36_B s34_B s34_L (by decide+kernel)
theorem s36_s_3:SliceProp true s36_R s36_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s36_B s33_B s33_L (by decide+kernel)
theorem s36_s_4:SliceProp true s36_R s36_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s36_B s32_B s32_L (by decide+kernel)
theorem s36_s_5:SliceProp true s36_R s36_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s36_B s2_B s2_L (by decide+kernel)
def s36_Z:List SliceD:=[(0x2222222222222222,4,[3,4,2],true),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x505050505050505,4,[1,3,4],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s36_s_0
 · exact s36_s_1
 · exact s36_s_2
 · exact s36_s_3
 · exact s36_s_4
 · exact s36_s_5
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[1,3,9,10,11,13,14,15,17,18,19,21,22,23],[0,2,4,5,6,7,8,12,16,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[2,8,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def s36_QM:List Nat:=[1,4,16,32,64,0x80,0x100,0x1000,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 6 6 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (4,2)))
def s36s:=Packed.states g_in5 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_4:=s36s 1 [0x47219647]
set_option maxHeartbeats 0 in
theorem s36_l_4:LevelN true s36_T 4 s36_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 6 [0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide+kernel)
def s36_x_4:=toC16 s36_d_4
set_option maxHeartbeats 0 in
theorem s36_n_4:1=s36_d_4.length:=rfl
def s36_d_5:=s36s 4 [0x1facc8fc8e47e1963f,0xb7]
set_option maxHeartbeats 0 in
theorem s36_l_5:LevelN true s36_T 5 s36_d_5:=levelStep_fast (nl:=1) (nx:=s36_x_4) (s36h 6 6 [0x48d01]) s36_cfg s36_l_4 s36_n_4 rfl (by decide+kernel)
def s36_x_5:=toC16 s36_d_5
set_option maxHeartbeats 0 in
theorem s36_n_5:4=s36_d_5.length:=rfl
def s36_d_6:=s36s 1 [31]
set_option maxHeartbeats 0 in
theorem s36_l_6:LevelN true s36_T 6 s36_d_6:=levelStep_fast (nl:=4) (nx:=s36_x_5) (s36h 2 6 [15]) s36_cfg s36_l_5 s36_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def s37_T:Nat:=0xaccfa000accfa
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0xcc00cc00cc00cc,3,[0,2,4],false):=mkSlice (w:=2) s37_B s4_B s4_L (by decide+kernel)
theorem s37_s_1:SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s37_B s18_B s18_L (by decide+kernel)
theorem s37_s_2:SliceProp true s37_R s37_T (0x3333333333333333,4,[0,2,4,3],false):=mkSlice (w:=0) s37_B s26_B s26_L (by decide+kernel)
def s37_Z:List SliceD:=[(0xcc00cc00cc00cc,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0x3333333333333333,4,[0,2,4,3],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s37_s_0
 · exact s37_s_1
 · exact s37_s_2
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[1,3,4,5,6,7,10,11,14,15,17,19],[0,2,8,9,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[2,8,16,32,64,0x80,0x400,0x800,0x4000,0x8000,0x20000,0x80000]
def s37_QM:List Nat:=[1,4,0x100,0x200,0x1000,0x2000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s37_C16:=toC16 s37_t.cuts
def s37_K16:=toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 3 3 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s37_PM s37_QM s37_C16 s37_K16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s37s:=Packed.states g_in5 g_bank 11
def s37h:=Packed.hints s37_code
def s37_d_5:=s37s 1 [31]
set_option maxHeartbeats 0 in
theorem s37_l_5:LevelN true s37_T 5 s37_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s37h 0 3 [0]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T:Nat:=0xaafcaafcaafcaafc
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s38_B s5_B s5_L (by decide+kernel)
def s38_Z:List SliceD:=[(0x3333333333333333,3,[0,2,3],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s38_QM:List Nat:=[1,2,0x100,0x400,0x1000,0x4000]
def s38_C16:=toC16 s38_t.cuts
def s38_K16:=toC16 (s38_t.kws.map mkKwM)
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s38_PM s38_QM s38_C16 s38_K16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s38s:=Packed.states g_in4 g_bank 11
def s38h:=Packed.hints s38_code
def s38_d_3:=s38s 1 [15]
set_option maxHeartbeats 0 in
theorem s38_l_3:LevelN true s38_T 3 s38_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s38h 0 1 [0]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T:Nat:=0x8888aaf08888aaf0
def s39_R:List Nat:=[0,1,2,3,4]
def s39_E:List (Nat×Nat×Nat):=[(0,8,9),(1,17,19),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
theorem s39_s_0:SliceProp true s39_R s39_T (0xcccc0000cccc,3,[0,2,3],false):=mkSlice (w:=2) s39_B s5_B s5_L (by decide+kernel)
theorem s39_s_1:SliceProp true s39_R s39_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s39_B s13_B s13_L (by decide+kernel)
theorem s39_s_2:SliceProp true s39_R s39_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false):=mkSlice (w:=1) s39_B s38_B s38_L (by decide+kernel)
def s39_Z:List SliceD:=[(0xcccc0000cccc,3,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=by
 intro s hs;simp only [s39_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s39_s_0
 · exact s39_s_1
 · exact s39_s_2
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[4,5,6,7,9,11,13,15,19,23,27,31],[0,1,2,3,8,10,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide+kernel)) (by decide+kernel)
def s39_PM:List Nat:=[16,32,64,0x80,0x200,0x800,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s39_QM:List Nat:=[1,2,4,8,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s39_C16:=toC16 s39_t.cuts
def s39_K16:=toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 3 3 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s39_PM s39_QM s39_C16 s39_K16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s39s:=Packed.states g_in5 g_bank 11
def s39h:=Packed.hints s39_code
def s39_d_5:=s39s 1 [31]
set_option maxHeartbeats 0 in
theorem s39_l_5:LevelN true s39_T 5 s39_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s39h 0 3 [0]) s39_cfg (LevelN_nil true s39_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def s40_T:Nat:=0x3ce03ce03ce03ce
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s40_B:baseOK s40_T s40_R s40_E=true:=by decide+kernel
theorem s40_s_0:SliceProp true s40_R s40_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s40_B s23_B s23_L (by decide+kernel)
def s40_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s40_Z_ok:∀ s ∈ s40_Z,SliceProp true s40_R s40_T s:=by
 intro s hs;simp only [s40_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s40_s_0
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s40_t:Tabs:=(s40_C.map (mkCut true s40_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
theorem s40_tp:TabsP true s40_R s40_T s40_t:=mkTabsP (cutsGood s40_Z_ok (by decide+kernel)) (by decide+kernel)
def s40_PM:List Nat:=[2,4,8,64,0x80,0x100,0x200]
def s40_QM:List Nat:=[1,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s40_C16:=toC16 s40_t.cuts
def s40_K16:=toC16 (s40_t.kws.map mkKwM)
theorem s40_cfg:DagCfg true s40_R s40_T s40_E s40_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s40_PM s40_QM s40_C16 s40_K16:=mkDagCfg s40_B s40_tp (by decide+kernel)
def s40_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s40s:=Packed.states g_in4 g_bank 11
def s40h:=Packed.hints s40_code
def s40_d_4:=s40s 1 [15]
set_option maxHeartbeats 0 in
theorem s40_l_4:LevelN true s40_T 4 s40_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s40h 0 1 [0]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T:Nat:=0x2acc2acc2acc2acc
def s41_R:List Nat:=[0,1,2,3]
def s41_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem s41_B:baseOK s41_T s41_R s41_E=true:=by decide+kernel
theorem s41_s_0:SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s41_B s3_B s3_L (by decide+kernel)
def s41_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s41_Z_ok:∀ s ∈ s41_Z,SliceProp true s41_R s41_T s:=by
 intro s hs;simp only [s41_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s41_s_0
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s41_t:Tabs:=(s41_C.map (mkCut true s41_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
theorem s41_tp:TabsP true s41_R s41_T s41_t:=mkTabsP (cutsGood s41_Z_ok (by decide+kernel)) (by decide+kernel)
def s41_PM:List Nat:=[4,8,64,0x80,0x200,0x800,0x2000]
def s41_QM:List Nat:=[1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s41_C16:=toC16 s41_t.cuts
def s41_K16:=toC16 (s41_t.kws.map mkKwM)
theorem s41_cfg:DagCfg true s41_R s41_T s41_E s41_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s41_PM s41_QM s41_C16 s41_K16:=mkDagCfg s41_B s41_tp (by decide+kernel)
def s41_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s41s:=Packed.states g_in4 g_bank 11
def s41h:=Packed.hints s41_code
def s41_d_4:=s41s 1 [15]
set_option maxHeartbeats 0 in
theorem s41_l_4:LevelN true s41_T 4 s41_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s41h 0 1 [0]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)

def s42_T:Nat:=0x3eee3eee3eee3eee
def s42_R:List Nat:=[0,1,2,3]
def s42_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s42_B:baseOK s42_T s42_R s42_E=true:=by decide+kernel
theorem s42_s_0:SliceProp true s42_R s42_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s42_B s10_B s10_L (by decide+kernel)
def s42_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false)]
theorem s42_Z_ok:∀ s ∈ s42_Z,SliceProp true s42_R s42_T s:=by
 intro s hs;simp only [s42_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s42_s_0
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s42_t:Tabs:=(s42_C.map (mkCut true s42_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
theorem s42_tp:TabsP true s42_R s42_T s42_t:=mkTabsP (cutsGood s42_Z_ok (by decide+kernel)) (by decide+kernel)
def s42_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s42_QM:List Nat:=[1,16,0x100,0x4000,0x8000]
def s42_C16:=toC16 s42_t.cuts
def s42_K16:=toC16 (s42_t.kws.map mkKwM)
theorem s42_cfg:DagCfg true s42_R s42_T s42_E s42_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s42_PM s42_QM s42_C16 s42_K16:=mkDagCfg s42_B s42_tp (by decide+kernel)
def s42_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s42s:=Packed.states g_in4 g_bank 11
def s42h:=Packed.hints s42_code
def s42_d_4:=s42s 1 [15]
set_option maxHeartbeats 0 in
theorem s42_l_4:LevelN true s42_T 4 s42_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s42h 0 1 [0]) s42_cfg (LevelN_nil true s42_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 5 := lowSearch s42_B s42_l_4 (by decide +kernel)

def s43_T:Nat:=0xac00ac00ac00ac
def s43_R:List Nat:=[0,1,2,3]
def s43_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s43_B:baseOK s43_T s43_R s43_E=true:=by decide+kernel
def s43_Z:List SliceD:=[]
theorem s43_Z_ok:∀ s ∈ s43_Z,SliceProp true s43_R s43_T s:=fun _ h=>by cases h
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s43_t:Tabs:=(s43_C.map (mkCut true s43_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
theorem s43_tp:TabsP true s43_R s43_T s43_t:=mkTabsP (cutsGood s43_Z_ok (by decide)) (by decide+kernel)
def s43_PM:List Nat:=[4,8,32,0x80]
def s43_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s43_C16:=toC16 s43_t.cuts
def s43_K16:=toC16 (s43_t.kws.map mkKwM)
theorem s43_cfg:DagCfg true s43_R s43_T s43_E s43_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s43_PM s43_QM s43_C16 s43_K16:=mkDagCfg s43_B s43_tp (by decide+kernel)
def s43_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s43s:=Packed.states g_in4 g_bank 11
def s43h:=Packed.hints s43_code
def s43_d_3:=s43s 1 [15]
set_option maxHeartbeats 0 in
theorem s43_l_3:LevelN true s43_T 3 s43_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s43h 0 0 [0]) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 4 := lowSearch s43_B s43_l_3 (by decide +kernel)

def stop_T:Nat:=0xaabb5173f1e05140
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0x1010000010100000,3,[3,5],false):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x5555000055550000,6,[2,3,1,5],false):=mkSlice (w:=16) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x3000300000000000,3,[0,4],true):=mkSlice (w:=44) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x50000000500000,3,[1,5],false):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x300030000000000,3,[0,4],true):=mkSlice (w:=40) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0x300000003000000,3,[0,5],true):=mkSlice (w:=24) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0x101000001010000,3,[3,5],false):=mkSlice (w:=16) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xc0c0c0c000000000,3,[0,4],true):=mkSlice (w:=38) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0x3030303000000000,4,[3,0,4],true):=mkSlice (w:=36) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x55550000,3,[2,3,1],false):=mkSlice (w:=16) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xff00ff0000000000,5,[1,2,0,4],true):=mkSlice (w:=40) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0x33330000,3,[2,3,0],false):=mkSlice (w:=16) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,6,[4,0,2,5],false):=mkSlice (w:=10) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xf000f0000000000,4,[1,0,4],true):=mkSlice (w:=40) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xcc00cc0000000000,4,[0,4,2],false):=mkSlice (w:=42) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xc000c00000000000,3,[0,4],true):=mkSlice (w:=46) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xffff0000ffff,6,[5,2,3,1,0],false):=mkSlice (w:=0) stop_B s37_B s37_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0x3333000033330000,6,[0,2,5,3],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x303000003030,3,[5,3,0],false):=mkSlice (w:=4) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xffffffff,6,[2,4,3,1,0],false):=mkSlice (w:=0) stop_B s39_B s39_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x101010101010101,4,[3,5,4],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0x303030300000000,4,[3,0,4],true):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0x3030303030303030,7,[4,0,5,3],false):=mkSlice (w:=4) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0x5500000055,3,[2,5,1],false):=mkSlice (w:=0) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xffffffff00000000,7,[1,3,2,0,4],true):=mkSlice (w:=32) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xcccccccc00000000,4,[0,4,2],false):=mkSlice (w:=34) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0x55000000550000,4,[2,5,1],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xff000000ff000000,5,[1,5,2,0],true):=mkSlice (w:=24) stop_B s40_B s40_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xf0f00000f0f0000,6,[5,0,3,1],false):=mkSlice (w:=16) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xf0000000f000000,4,[1,0,5],true):=mkSlice (w:=24) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0x303030303030303,6,[5,4,0,3],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0x505000005050000,4,[3,5,1],false):=mkSlice (w:=16) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xc000c000000000,3,[0,4],true):=mkSlice (w:=38) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xff000000ff0000,6,[0,2,5,1],false):=mkSlice (w:=16) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0x5555,3,[2,3,1],false):=mkSlice (w:=0) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[1,3,0,4],true):=mkSlice (w:=32) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0x55005500550055,5,[2,5,4,1],false):=mkSlice (w:=0) stop_B s41_B s41_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0x3300000033000000,4,[5,2,0],true):=mkSlice (w:=24) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xffff,4,[2,3,1,0],false):=mkSlice (w:=0) stop_B s43_B s43_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xf000f000f000f0,7,[4,0,5,1],false):=mkSlice (w:=4) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xf000f0,3,[4,1,0],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0x30303030,3,[4,3,0],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0x33333333,4,[2,4,3,0],false):=mkSlice (w:=0) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[1,5,2,0,4],true):=mkSlice (w:=8) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0x300030003000300,4,[0,4,5],true):=mkSlice (w:=8) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0xf0000000f0,3,[5,1,0],false):=mkSlice (w:=4) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0x505050505050505,5,[3,5,4,1],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xcc000000cc000000,3,[0,2,5],false):=mkSlice (w:=26) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[5,4,0,3,1],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0x555500005555,4,[2,3,5,1],false):=mkSlice (w:=0) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xcc00cc00000000,4,[0,4,2],false):=mkSlice (w:=34) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,2,3,1,5],false):=mkSlice (w:=16) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xc000c000c000c0,4,[5,0,4],true):=mkSlice (w:=6) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xff00ff00000000,5,[1,2,0,4],true):=mkSlice (w:=32) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xf000f000f000f00,5,[1,0,4,5],true):=mkSlice (w:=8) stop_B s42_B s42_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0x3333333333333333,9,[4,0,2,5,3],false):=mkSlice (w:=0) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xff00ff,4,[2,4,1,0],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0x30300000303,3,[5,3,0],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xf000f000000000,4,[1,0,4],true):=mkSlice (w:=36) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0x3300330033003300,6,[5,2,0,4],true):=mkSlice (w:=8) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,6,[4,0,2,5],false):=mkSlice (w:=2) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0x303000003030000,4,[5,0,3],false):=mkSlice (w:=16) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62:SliceProp true stop_R stop_T (0xf0f00000f0f,4,[5,3,0,1],false):=mkSlice (w:=0) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63:SliceProp true stop_R stop_T (0xf0f0f0f0,4,[4,1,3,0],false):=mkSlice (w:=4) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64:SliceProp true stop_R stop_T (0xff00ff00ff00ff,9,[4,0,2,5,1],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65:SliceProp true stop_R stop_T (0x3000300030003000,4,[5,0,4],true):=mkSlice (w:=12) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66:SliceProp true stop_R stop_T (0xcc000000cc0000,3,[0,2,5],false):=mkSlice (w:=18) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_67:SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[4,0,2,5],false):=mkSlice (w:=2) stop_B s17_B s17_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x1010000010100000,3,[3,5],false),(0x5555000055550000,6,[2,3,1,5],false),(0x3000300000000000,3,[0,4],true),(0x50000000500000,3,[1,5],false),(0x300030000000000,3,[0,4],true),(0x300000003000000,3,[0,5],true),(0x101000001010000,3,[3,5],false),(0xc0c0c0c000000000,3,[0,4],true),(0x3030303000000000,4,[3,0,4],true),(0x55550000,3,[2,3,1],false),(0xff00ff0000000000,5,[1,2,0,4],true),(0x33330000,3,[2,3,0],false),(0xcc00cc00cc00cc00,6,[4,0,2,5],false),(0xf000f0000000000,4,[1,0,4],true),(0xcc00cc0000000000,4,[0,4,2],false),(0xc000c00000000000,3,[0,4],true),(0xffff0000ffff,6,[5,2,3,1,0],false),(0x3333000033330000,6,[0,2,5,3],false),(0x303000003030,3,[5,3,0],false),(0xffffffff,6,[2,4,3,1,0],false),(0x101010101010101,4,[3,5,4],false),(0x303030300000000,4,[3,0,4],true),(0x3030303030303030,7,[4,0,5,3],false),(0x5500000055,3,[2,5,1],false),(0xffffffff00000000,7,[1,3,2,0,4],true),(0xcccccccc00000000,4,[0,4,2],false),(0x55000000550000,4,[2,5,1],false),(0xff000000ff000000,5,[1,5,2,0],true),(0xf0f00000f0f0000,6,[5,0,3,1],false),(0xf0000000f000000,4,[1,0,5],true),(0x303030303030303,6,[5,4,0,3],false),(0x505000005050000,4,[3,5,1],false),(0xc000c000000000,3,[0,4],true),(0xff000000ff0000,6,[0,2,5,1],false),(0x5555,3,[2,3,1],false),(0xf0f0f0f00000000,5,[1,3,0,4],true),(0x55005500550055,5,[2,5,4,1],false),(0x3300000033000000,4,[5,2,0],true),(0xffff,4,[2,3,1,0],false),(0xf000f000f000f0,7,[4,0,5,1],false),(0xf000f0,3,[4,1,0],false),(0x30303030,3,[4,3,0],false),(0x33333333,4,[2,4,3,0],false),(0xff00ff00ff00ff00,8,[1,5,2,0,4],true),(0x300030003000300,4,[0,4,5],true),(0xf0000000f0,3,[5,1,0],false),(0x505050505050505,5,[3,5,4,1],false),(0xcc000000cc000000,3,[0,2,5],false),(0xf0f0f0f0f0f0f0f,8,[5,4,0,3,1],false),(0x555500005555,4,[2,3,5,1],false),(0xcc00cc00000000,4,[0,4,2],false),(0xffff0000ffff0000,8,[0,2,3,1,5],false),(0xc000c000c000c0,4,[5,0,4],true),(0xff00ff00000000,5,[1,2,0,4],true),(0xf000f000f000f00,5,[1,0,4,5],true),(0x3333333333333333,9,[4,0,2,5,3],false),(0xff00ff,4,[2,4,1,0],false),(0x30300000303,3,[5,3,0],false),(0xf000f000000000,4,[1,0,4],true),(0x3300330033003300,6,[5,2,0,4],true),(0xcc00cc00cc00cc,6,[4,0,2,5],false),(0x303000003030000,4,[5,0,3],false),(0xf0f00000f0f,4,[5,3,0,1],false),(0xf0f0f0f0,4,[4,1,3,0],false),(0xff00ff00ff00ff,9,[4,0,2,5,1],false),(0x3000300030003000,4,[5,0,4],true),(0xcc000000cc0000,3,[0,2,5],false),(0xcccccccccccccccc,6,[4,0,2,5],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_58
 · exact stop_s_59
 · exact stop_s_60
 · exact stop_s_61
 · exact stop_s_62
 · exact stop_s_63
 · exact stop_s_64
 · exact stop_s_65
 · exact stop_s_66
 · exact stop_s_67
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(22,[(3,1,2)]),(22,[(0,0,2)]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(39,[(0,0,2)]),(41,[]),(42,[]),(43,[(2,1,3)]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(43,[(0,1,4)]),(48,[]),(49,[]),(12,[(0,0,1)]),(39,[(3,1,2)]),(50,[]),(43,[(0,3,4)]),(12,[(0,0,3)]),(51,[]),(52,[]),(48,[(2,0,2)]),(53,[]),(54,[]),(55,[(0,0,3)]),(56,[]),(24,[(0,3,4)]),(55,[(3,1,3)]),(57,[]),(43,[(3,3,4)]),(58,[]),(59,[]),(43,[(0,1,3)]),(60,[]),(12,[(2,0,1)]),(61,[]),(55,[(0,0,3),(1,5,1)]),(48,[(0,0,1)]),(24,[(1,3,4)]),(43,[(0,3,4),(0,1,4)]),(24,[(3,3,4)]),(43,[(0,1,4),(1,5,3)]),(55,[(0,0,1)]),(55,[(1,1,3),(0,5,0)]),(55,[(0,1,3)]),(62,[]),(55,[(2,0,3)]),(22,[(3,1,3)]),(24,[(2,3,4)]),(55,[(2,0,1),(0,5,3)]),(43,[(2,1,3),(0,5,4)]),(12,[(0,0,1),(0,0,3)]),(63,[]),(55,[(2,0,1)]),(55,[(0,0,3),(3,5,2)]),(64,[(0,0,3)]),(65,[]),(55,[(1,1,3)]),(55,[(0,0,1),(3,5,3)]),(55,[(0,0,3),(0,0,1)]),(55,[(2,1,3)]),(43,[(0,3,4),(0,4,1),(1,3,6)]),(55,[]),(43,[(0,3,4),(3,5,1)]),(64,[(3,1,3)]),(55,[(3,1,3),(3,5,0)]),(43,[(3,1,4)]),(55,[(0,1,0),(0,0,3),(1,1,6)]),(55,[(2,0,3),(1,5,1)]),(60,[(0,0,1)]),(64,[(1,1,3),(0,5,0)]),(64,[(3,1,3),(3,5,0)]),(43,[(2,1,3),(3,5,4)]),(51,[(1,1,4)]),(64,[(0,0,3),(3,5,2)]),(64,[(0,0,1)]),(43,[(0,1,4),(3,5,3)]),(64,[(2,1,3)]),(64,[(0,0,1),(3,5,3)]),(64,[(2,0,3)]),(55,[(0,0,1),(3,5,4)]),(64,[(0,0,3),(1,5,1)]),(64,[(1,1,3)]),(64,[(0,0,3),(0,0,1)]),(64,[(0,1,3)]),(64,[(2,0,1)]),(24,[(0,3,4),(1,3,4)]),(64,[(0,1,0),(0,0,3),(1,1,6)]),(64,[(2,0,1),(0,5,3)]),(64,[]),(43,[(0,1,4),(1,5,2)]),(66,[]),(43,[(0,1,3),(0,5,4)]),(55,[(0,0,3),(3,5,4)]),(43,[(0,3,4),(3,3,4)]),(55,[(2,1,3),(3,5,4)]),(64,[(2,0,3),(1,5,1)]),(55,[(3,1,3),(3,5,4)]),(55,[(0,0,3),(0,5,4)]),(22,[(0,0,3)]),(55,[(1,1,3),(0,0,5),(1,1,6)]),(55,[(3,1,4),(3,5,0)]),(33,[(3,2,3)]),(55,[(3,1,4),(3,5,3)]),(55,[(3,1,4),(0,5,3)]),(55,[(3,3,4),(3,5,0)]),(55,[(0,3,4)]),(55,[(3,1,4),(0,0,1)]),(55,[(0,0,4)]),(39,[(3,1,3)]),(55,[(0,1,2)]),(48,[(0,0,1),(1,5,2)]),(55,[(3,3,4)]),(55,[(3,1,4)]),(43,[(0,1,4),(2,5,3)]),(55,[(3,3,4),(1,5,1)]),(55,[(0,1,3),(3,5,4)]),(33,[(2,1,2)]),(64,[(0,0,1),(3,5,4)]),(55,[(0,1,4)]),(55,[(3,1,4),(2,0,1)]),(55,[(0,1,4),(3,5,3)]),(55,[(2,0,1),(0,5,4)]),(55,[(2,2,3)]),(64,[(0,1,3),(3,5,2)]),(55,[(0,0,4),(0,0,1)]),(43,[(3,3,4),(3,5,1)]),(43,[(2,1,3),(0,1,3)]),(43,[(0,1,4),(0,5,3)]),(55,[(2,2,3),(0,0,3)]),(64,[(0,0,3),(3,5,4)]),(55,[(0,0,2)]),(55,[(0,1,2),(0,0,3)]),(60,[(0,0,3)]),(60,[(2,0,1)]),(43,[(0,1,3),(3,5,4)]),(55,[(3,1,3),(3,5,2)]),(55,[(3,1,4),(0,0,3)]),(55,[(0,3,4),(3,1,4)]),(55,[(2,2,3),(3,1,3)]),(55,[(3,1,3),(0,0,2)]),(55,[(0,4,0),(0,5,3),(1,1,6)]),(55,[(0,3,4),(0,0,1)]),(55,[(3,1,3),(0,1,2)]),(43,[(0,4,1),(1,3,5),(1,2,5)]),(43,[(0,3,4),(0,4,1),(2,3,6)]),(55,[(2,4,3),(3,5,0),(1,1,6)]),(55,[(2,0,1),(0,3,4)]),(55,[(0,1,0),(3,5,4),(2,6,3)]),(55,[(3,3,4),(0,0,1)]),(43,[(0,3,4),(0,4,1),(1,2,6)]),(64,[(3,1,4)]),(64,[(2,1,3),(3,5,4)]),(43,[(0,3,4),(0,4,1),(1,3,6),(1,2,6)]),(55,[(3,1,3),(0,0,4)]),(64,[(3,1,4),(0,0,3),(2,5,6)]),(55,[(0,1,0),(3,5,4),(0,6,3)]),(55,[(3,1,4),(0,5,0)]),(55,[(0,2,0),(2,1,5),(0,0,3)]),(55,[(3,1,4),(0,0,3),(2,5,6)]),(60,[(0,0,1),(0,0,3)]),(64,[(3,1,4),(0,5,3)]),(55,[(3,3,4),(2,0,1)]),(55,[(3,1,3),(3,1,4)]),(55,[(0,1,0),(3,1,4),(0,0,3)]),(55,[(0,0,3),(1,1,5),(0,4,6)]),(55,[(0,1,0),(3,5,4),(3,6,3)]),(64,[(3,1,3),(3,5,4)]),(55,[(0,1,0),(3,5,4),(1,6,3)]),(64,[(3,1,4),(3,5,3)]),(43,[(2,1,3),(0,1,4)]),(55,[(3,1,4),(0,0,3),(1,5,6)]),(55,[(3,1,0),(0,5,3),(3,6,4)]),(64,[(0,0,3),(0,5,4)]),(64,[(3,1,4),(3,5,0)]),(55,[(0,0,3),(2,4,5),(1,6,1)]),(43,[(0,1,3),(0,1,4)]),(55,[(2,2,3),(3,5,1)]),(55,[(0,0,2),(3,5,1)]),(64,[(0,3,4)]),(43,[(0,4,1),(3,3,5),(1,2,5)]),(64,[(3,1,4),(0,0,1)]),(64,[(0,1,3),(3,5,4)]),(64,[(3,1,4),(0,0,3)]),(55,[(3,1,4),(0,0,3),(1,1,6)]),(55,[(0,1,0),(0,0,3),(2,4,6)]),(55,[(0,1,0),(3,1,4),(0,6,0)]),(64,[(3,1,0),(0,5,3),(3,6,4)]),(64,[(3,1,0),(0,5,3),(3,6,2)]),(55,[(0,1,0),(3,1,4),(0,0,3),(2,6,7)]),(55,[(0,1,0),(3,5,3),(3,6,4)]),(55,[(0,1,0),(3,5,4),(0,4,3)]),(64,[(3,1,4),(3,1,3)]),(43,[(3,3,1),(3,5,4),(0,4,1)]),(55,[(0,1,0),(2,4,3),(1,6,5)]),(55,[(3,1,4),(0,0,3),(2,4,6)]),(55,[(0,1,0),(3,5,4),(2,4,3)]),(64,[(0,1,0),(3,1,4),(0,0,3),(2,6,7)]),(60,[(0,0,3),(3,4,2)]),(64,[(0,1,0),(3,5,4),(0,6,3)]),(55,[(0,1,0),(0,0,3),(1,1,6),(0,4,7)]),(43,[(0,3,1),(3,5,4),(0,4,1)]),(55,[(3,1,4),(3,5,3),(0,4,3)]),(64,[(3,1,4),(0,0,3),(1,1,6)]),(55,[(3,1,0),(3,1,4),(3,6,0)]),(55,[(0,1,2),(1,5,3),(0,0,6)]),(55,[(0,1,0),(3,1,4),(0,0,3),(2,4,7)]),(55,[(0,0,2),(0,0,4)]),(64,[(3,1,4),(0,0,3),(2,2,6)]),(64,[(3,3,4),(0,0,1)]),(55,[(0,1,0),(3,1,4),(0,4,3)]),(64,[(0,1,0),(3,1,4),(0,0,3)]),(55,[(3,1,0),(3,1,4),(0,4,3)]),(64,[(3,1,4),(3,5,3),(3,6,2)]),(64,[(0,1,4)]),(64,[(3,1,4),(0,0,3),(1,5,6)]),(64,[(3,1,4),(2,0,1)]),(39,[(0,0,3)]),(64,[(0,1,0),(3,5,4),(2,6,3)]),(55,[(3,1,3),(3,5,4),(0,4,0)]),(64,[(0,1,0),(0,0,3),(2,4,6)]),(55,[(0,2,0),(2,1,5),(0,4,0)]),(64,[(3,1,4),(0,5,0)]),(64,[(0,0,3),(2,2,5),(2,4,5)]),(55,[(3,1,4),(0,1,2)]),(55,[(0,0,2),(0,0,3)]),(55,[(3,1,3),(3,5,4),(3,1,4)]),(55,[(2,2,3),(3,5,0)]),(55,[(0,0,2),(1,5,3)]),(55,[(0,1,2),(3,5,0)]),(64,[(0,1,0),(0,0,3),(2,2,6)]),(64,[(0,0,3),(2,2,5),(2,6,1)]),(55,[(0,1,2),(1,5,3)]),(64,[(0,1,0),(2,4,3),(1,6,5)]),(64,[(0,1,0),(3,5,4),(1,6,3)]),(64,[(3,1,4),(0,0,3),(2,4,6)]),(64,[(0,1,0),(3,5,4),(3,6,3)]),(55,[(0,1,2),(0,1,4)]),(67,[(0,0,3),(3,4,2)]),(55,[(3,1,4),(2,2,3),(1,6,5)]),(55,[(0,2,0),(2,1,5),(0,0,3),(1,6,7)]),(55,[(0,2,0),(0,0,3),(1,1,6)]),(64,[(3,1,0),(3,1,4),(3,6,0)]),(55,[(0,1,2),(1,5,3),(0,0,6),(1,1,7)]),(64,[(0,1,0),(3,1,4),(0,6,0)]),(64,[(0,0,3),(2,4,5),(1,6,1)]),(64,[(0,1,0),(3,5,3),(3,6,4)]),(55,[(0,1,2),(0,0,3),(1,5,6)]),(55,[(3,1,4),(0,0,2)]),(64,[(0,1,0),(3,1,4),(0,0,3),(2,4,7)]),(55,[(2,2,3),(3,1,4)]),(64,[(0,1,0),(3,5,4),(2,4,3)]),(64,[(0,3,4),(3,1,4)]),(55,[(3,1,4),(3,5,2)]),(64,[(3,1,3),(3,5,4),(3,1,4)]),(64,[(0,1,0),(3,5,4),(0,4,3)]),(64,[(3,1,4),(3,5,3),(0,4,3)]),(64,[(0,1,0),(3,1,4),(0,0,3),(2,2,7)]),(64,[(3,1,0),(3,1,4),(0,4,3)]),(48,[(3,2,3)]),(64,[(0,1,0),(3,1,4),(0,4,3)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[6,8,12,14,21,22,23,24,28,29,30,31,32,33,36,37,38,40,44,46,48,49,51,52,53,55,57,59,61,63],[0,1,2,3,4,5,7,9,10,11,13,15,16,17,18,19,20,25,26,27,34,35,39,41,42,43,45,47,50,54,56,58,60,62])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[64,0x100,0x1000,0x4000,0x200000,0x400000,0x800000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,0x80,0x200,0x400,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x2000000,0x4000000,0x8000000,0x400000000,0x800000000,0x8000000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x800000000000,0x4000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 302 302 0x3ffffffff 30 34 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (65539,11)) else (117,10)) else (bif bt v 9 then (110,10) else (108,10))) else (bif bt v 8 then (bif bt v 9 then (100,10) else (99,10)) else (bif bt v 9 then (93,10) else (89,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (83,10) else (81,10)) else (bif bt v 9 then (71,10) else (65,10))) else (bif bt v 8 then (104,9) else (102,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (92,9) else (91,9)) else (bif bt v 8 then (90,9) else (86,9))) else (bif bt v 7 then (bif bt v 8 then (82,9) else (80,9)) else (bif bt v 8 then (79,9) else (78,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (77,9) else (75,9)) else (bif bt v 8 then (74,9) else (73,9))) else (bif bt v 7 then (bif bt v 8 then (72,9) else (70,9)) else (bif bt v 8 then (69,9) else (68,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (67,9) else (64,9)) else (bif bt v 8 then (62,9) else (61,9))) else (bif bt v 7 then (bif bt v 8 then (60,9) else (56,9)) else (bif bt v 8 then (51,9) else (50,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (49,9) else (48,9)) else (bif bt v 8 then (47,9) else (44,9))) else (bif bt v 7 then (bif bt v 8 then (43,9) else (34,9)) else (66,8))) else (bif bt v 6 then (bif bt v 7 then (63,8) else (59,8)) else (bif bt v 7 then (58,8) else (57,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (55,8) else (54,8)) else (bif bt v 7 then (53,8) else (52,8))) else (bif bt v 6 then (bif bt v 7 then (46,8) else (42,8)) else (bif bt v 7 then (41,8) else (39,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (38,8) else (36,8)) else (bif bt v 7 then (33,8) else (15,8))) else (bif bt v 6 then (bif bt v 7 then (7,8) else (2,8)) else (45,7))) else (bif bt v 5 then (bif bt v 6 then (40,7) else (37,7)) else (bif bt v 6 then (35,7) else (32,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (31,7) else (30,7)) else (bif bt v 6 then (29,7) else (28,7))) else (bif bt v 5 then (bif bt v 6 then (26,7) else (22,7)) else (bif bt v 6 then (21,7) else (20,7)))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (13,7) else (10,7)) else (bif bt v 6 then (8,7) else (5,7))) else (bif bt v 5 then (bif bt v 6 then (4,7) else (3,7)) else (27,6))) else (bif bt v 4 then (bif bt v 5 then (25,6) else (24,6)) else (bif bt v 5 then (23,6) else (19,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (18,6) else (17,6)) else (bif bt v 5 then (16,6) else (14,6))) else (bif bt v 4 then (bif bt v 5 then (12,6) else (11,6)) else (bif bt v 5 then (9,6) else (6,6)))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (1,6) else (0,6)) else (65544,5)) else (bif bt v 4 then (65542,5) else (65541,5))) else (bif bt v 3 then (65543,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 5 [0x46ca1c059e50b34e0,0x8b44a62380a2039422,0x2048421]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 302 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:5=stop_d_3.length:=rfl
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 302 302 5 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nl:=5) (nx:=stop_x_3) hs stop_cfg stop_l_3 stop_n_3 rfl h
def stopd4_0:=stops 40 [0xc700103240b3650b1,0x81932e4800044d3120,0xc226480400b499200,0x1971c88160801c2002,0x64320881a00c1c2476,0x58c0181842d0480305,0xc28721c2930e400b3a,0x42c426c41c28820419,0x828821cd015662acf9,0x324070a1a79c820e6,0x480004c531201c9001,0x80400b58920081b12e,0x2300899c80020c2624,0x8711b606888d861962,0x237a0b111b2978e11,0xd9679438446ca1669e,0x859a900211b287088,0x38446011b0890602cf,0x480727014387004407,0x202988804e11180a62,0x8026298900e4e00819,1]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 10 302 [0x310980c0613119c062,1]) (by decide+kernel)
def stopd4_1:=stops 28 [0x5ac490040d8880520,0x850e4c05a213124023,0x318c203f444ce42d13,0x610c68431210c61da0,0x650a6d012618c13610,0xd1439026c21a798c2d,0x20c218c2044ca1c93a,0xa2c318d00a24318d08,0x9863185b4209a98d00,0xc634016b0c630b696,0xd200ff00b4272169e8,0x2b6226900801683c,0xe69008002261e69008,0x40f3989000083081,0x40915c5b4706318]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 8 305 [0x6fa06040c4062]) (by decide+kernel)
def stop_d_4:=(stopd4_0 ++ stopd4_1)
theorem stop_l_4:stopL4 stop_d_4:=(LevelN_append stopl4_0 stopl4_1)
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:68=stop_d_4.length:=by decide+kernel
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 302 302 68 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=68) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x2ba98f11818618f4,0x3c54144c788cd018f4,0x31e25030d31e251350,0xe9e211e30a1ca13651,0x31e230a0859ca51308,0x26000206bc9960d051,0x4002064cb02808193,0x81032e49000c093124,0x2b4c788008985bd211,0x44c90063800870801,0xc08920008997242200,0x481fe0060449033400,0x418c0892080032d2,0x822d263a84050da3a8,0x840619240017a31524,0x63d02f463c0c92001,0xa64c02f53503c46246,0x16247a0131e2d00043,0x1549002618b3c503c0,0x9c20221a89c2d000c1,0x4e040392420801a8]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 26 302 [0x184ddf2773ce4fff9,0x309b9e48c66333b923,0x1b6c4b6dcf2260]) (by decide+kernel)
def stopd5_1:=stops 40 [0xe23030e59e881608ab,0x5a25a3231e80130e59,0xe4914096a63c48ed71,0x48a08ec31e8008ec35,0x6065c612404008ec32,0x31469e2002b5318484,0xc61210010e98c26001,0x8438c1004c90870804,0x18e00c1c218e080184,0x23b5c72804cb8c242,0x22c31e82000c54920,0x2089620022d31e23,0xb064c9800785832658,0x8d0c7a081c013242a0,0xc54920018d4c788c1,0x183229183263c44e40,0x5264c22464c788c71,0x12418e04ec32282720,0x4440209863c440018f,0x71aa0104cb150e0326,0xc70018f118e1]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 18 308 [0x2311a1c32dbb40c0ee,0xe647e51ffff9136d]) (by decide+kernel)
def stopd5_2:=stops 40 [0x8004d30f10e50098f1,0xf40c9971e2200064c9,0x28181ae19140831818,0x3032e49000c1cd0c92,0x194408d50303228146,0x462460645023400c78,0x324831055e0649023,0x62490063c0c824018f,0xa4831e065c920018f2,0x181ba228305643044,0x44a48a06380c2e2a84,0xa4018e032283030858,0x82da3031e831c065c8,0xc01819148030309aa2,0xa0322900606988a0b6,0xe3498065c2be7a4019,0xb48431c006c9c23032,0x638014b38431c10014,0x10cd0098f140d00588,0x1a282e00b10047e98f,0x1e21fe0131e282f000,0x18e0171e22031c0]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 26 304 [0x701efebb4135091f92,0x413801d41380137013,0x8e76c13801d7504dc0,0xfff904d]) (by decide+kernel)
def stopd5_3:=stops 40 [0xc02d19e283218e00f1,0x52a63c40041a63c431,0x61863d00102ae3c400,0xe143b000aee23c4e0,0xe140d7924381261d82,0x8238503248734063d0,0x9ca531503c5414c478,0x72880070a24870a0b7,0x23c4e06b94394e145c,0x441426ca623c4a061e,0xe253108e9e213608e1,0x39411cd05105d05311,0x12c020e14390e140ab,0x50103624c00040d7b,0x38126248080040d896,0x10b7a42702065c9200,0x10e10025788f10013,0x2e4844000989201c90,0x449040039692400131,0xd820e0d59c80020ce0,0x20e0809]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 40 307 [0xe804ecd413a01390b9,0x79c13d3904f004e804,0x13e3504e804fc04f8e,0x1013f013c013a01400,0x4027477c1430142014,0x288720a080a19a828,0x88028602840284028a,0x28a027602]) (by decide+kernel)
def stopd5_4:=stops 40 [0x308b588ea1027b68ea,0xec9c23004490460b47,0xf1c0236c0f1107044c,0x30c025788f1c018788,0x809058624870300d89,0x8877d11c030ec31223,0xa4a061ce300c8a6061,0x7008dad29e220e09ed,0x11b0859a9808d942c,0xb0878e011b2cf0890e,0x9082c0236112118711,0x8e1c1a311e380a5ec4,0xcf11872988f1241298,0x580160298921298877,0x1c206c49860081af62,0x6a69082c0103625806,0x2480727004387004c4,0x460098880521118026,0x870a1a99ca20e5ac49,0x1c284027288c070a24,0x103100a4980e049892,0x46039692438]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 64 324 [0xc0520051c051805182,0x8051c0524e70520051,0x52c05340530052c052,0x51c0538053005380,0x9df0540053c0534052,0x1014d39e705283a0a4,0xa02a877c1530152015,0x905500544ef82ac02a,0x801570152014f01503,0x153015501500155015,0xc8082a402ae77c1560,0x50554a302a651a8c0a,0x15701563]) (by decide+kernel)
def stopd5_5:=stops 40 [0x1c9c058e02d1381124,0xfa1261cc2024444ce6,0x3f6d1cc10320d9cc1,0x4e10e69c203f422482,0x6398408986f9cc1fab,0x3418fdb40635820458,0xd728638e2818e61c0,0x9b1c50c741d2853f6,0x39bb0828730ed050c7,0x3a73420c325c2060ab,0x1068417a10e60bd081,0xe6852000441a134501,0xa6880011241890818,0x2409b41f25c9680c6b,0x4741032e49003a0931,0x20dd0449040075692,0x34219c2d63796a8be0,0x12619c11a12619d082,0xa16b0c57380930ce84,0x200930e]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 13 345 [0xff2d7ffc80c44ec262,0x9aa3a26f]) (by decide+kernel)
def stopd5_6:=stops 40 [0xae16b9857043530ea,0x1133b0221095c2d61,0xc40008830816b2b840,0xd0110605a020641826,0x85261cda022e31c400,0xa5ae50a70830850e60,0x880851060410a121a0,0xab31c10c784288284d,0x3ce611a021441b4040,0x4289208b450e60850d,0xc06831c016a92f3840,0x18e5aa3b96a9425c23,0x84dad4943c426c23ca,0x14243646a82284866a,0xe13631a4b84d88286b,0xd5cd54a1e411fa0a18,0x286b27a1aa9410b398,0xca1e25042cd64e618f,0x728c7944233c4d5c63,0x431e50d518f28216]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 23 349 [0x588c96c26203018cce,0x86c464562324b10fd2,0x80c40a0b0187e]) (by decide+kernel)
def stopd5_7:=stops 40 [0xada02ac9718f28c8d5,0x8924e1050f411a0a1,0x94784004491b0f080,0x7011068420004419,0x9800b594ee022e31c4,0xa035c20641820c2063,0x11a00220ca0d6c31cc,0x49883046a808190684,0xba11a0020651023400,0x5fa0c11a31210320c6,0xc51218224e684a020,0xd0a0040c8340081ba2,0x420012620c84e1031c,0x2c30449cd082065c83,0x10320d0020609d418a,0x9720c01c0498834070,0x41847e0040c9238081,0x6d8010320d00206135,0xa020641a0040d31061,0x819042d38018c681,0xb586399404987308fc,0x6c0024c49000]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 35 355 [0x621377c0c4ffdcc062,0x5df3480c54fbf4fbe0,0x668188d4fbe46d1a8c,0x3ae307fbb]) (by decide+kernel)
def stopd5_8:=stops 40 [0x10d4c489000093122,0x2d610e6002d730e60,0x40c69600830930e60,0x65c913608197248d80,0xc73040cb8d2448020,0x221486680089216b84,0x280089208f86280089,0x47c31600008a214786,0x81cc51e18b00004510,0x42b398021594e10612,0x2a1687f80089207f80,0x490400113396700b47,0x4e100022c0d8004184,0x308914e100021a5810,0xcc0020c21a48900008,0x10010bc22481061171,0x442139a700096924,0x1044d249c2005a490,0x133927080022692080,0x9c2000ad845804001,0x40f348270800103cd6,0x1249c0020c22482000,0x21884184492700093,0]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 31 351 [0x11479478d8163089ca,0x8405127691e51e416a,0x405b0058833605ac05,0x5b805ac05b405b005b,0x36e3605bc05b805bc0,14]) (by decide+kernel)
def stopd5_9:=stops 40 [0x19108b8e610005ace6,0x75084332b90cc6b4ae,0xa1086fe0ea0931086a,0x80f5088520101039d0,0x48e48a75085ab2a900,0x683ccea102b768ea10,0x8799d42056c44cea11,0x8925c705e863984089,0x5492084390072c21,0x7a00785831afac1384,0x670e0d70c670800876,0xcc39c6e0c830468e0c,0xb31dc05592e6c23831,0x63987041863987380a,0xc38006b8641870458,0x94078190608d1c0032,0xc2d686358b65e06398,0x2e031ac39c0d786419,0x2ad061ce03044a0c5b,0xc631216d0c6b0e7018,0x148860ab39a00e0]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 24 363 [0xc91b13a544a8a2a291,0xb81a92b12b6a6fffeb,0x7d37eed92b02e01a0]) (by decide+kernel)
def stopd5_10:=stops 40 [0x83055a0c5b6182ace6,0xe690881c0092521803,0x896e821733c440e001,0xd1be10c692e5ba2e65,0x86721f8be010f4a743,0xc8823788acc2ba1087,0x7e4b8800b5e7a2218f,0x1e20c11a11e00c7008,0xba11a01e20a18a11a0,0x387883421001e20c6,0xc078190670f1718e20,0x3c0c82ad8c00c63862,0x18c79c2003c49047e0,0xf425c73c22497802b2,0x11e18c7841064b8b6,0x308598e11ee02acc78,0x618c70c58019920d00,0x6863585b44d4978049,0x2e80c6b68984b8628b,0x8f862c00c8a06]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 23 311 [0x1630b947bfaf7f5d4d,0xb300b89afdd4b5d4,0x6a0ad80af00b880b8]) (by decide+kernel)
def stopd5_11:=stops 27 [0x1c190628f0c5801914,0xe60e500b6678862c0,0xa0800183cd300022b3,0x888a865c734e0830c7,0x78c2acc70cd00b6a7,0x700882538438a796d0,0x7f805b73c4744454a,0x4e003627a4e1027e7a,0x111cf40088a3627a,0x1e690ce10005d5241,0xf1001061e678881930,0x49e20110cb6001e730,0xca714f5b92d401b1a2,0x2ca718f14f2d423c53,0x53c4]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 10 366 [0x3b9479d7920eb9d75]) (by decide+kernel)
def stop_d_5:=(((stopd5_0 ++ (stopd5_1 ++ stopd5_2)) ++ (stopd5_3 ++ (stopd5_4 ++ stopd5_5))) ++ ((stopd5_6 ++ (stopd5_7 ++ stopd5_8)) ++ (stopd5_9 ++ (stopd5_10 ++ stopd5_11))))
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append (LevelN_append (LevelN_append stopl5_0 (LevelN_append stopl5_1 stopl5_2)) (LevelN_append stopl5_3 (LevelN_append stopl5_4 stopl5_5))) (LevelN_append (LevelN_append stopl5_6 (LevelN_append stopl5_7 stopl5_8)) (LevelN_append stopl5_9 (LevelN_append stopl5_10 stopl5_11))))
def stop_x_5:=toC16 stop_d_5
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_5:467=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 302 302 467 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=467) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x30574f5003030cf5,0x8018263c400c601934,0xd46045c76880030225,0x98f1185031e8006683,0xa503d540c287a8028,0x3630a1ea30a0619ea3,0x19a0a1ea30a08e9ea1,0x6040d79642898b1,0xa06040c9a000819326,0x226484100181032c8,0x3504c4028089931011,0x44941000899210011,0x5003020b7a4a002b46,0x708018112500304acf,0x181124100800c08b20,0x8b9259c08004494400,0x842ac4050843a800c0,0x206044b04044c75063,0xc5496081968ee6c,0xc8c9a3400315248d,0xd0]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 95 302 [0x6470481c0c8e262472,0xe48603098b9c91c0c4,0xc4643299c0f3b189dc,0x13109b4cee70343c80,0xc97286d323973f3df2,0x4c8f248f7dca62e74d,0xd0c409ffca3c903a19,0x7a33c09fe8eb4623f,0x98cce62732de490d26,0x91030]) (by decide+kernel)
def stopd6_1:=stops 40 [0x63c0cb2000bd182934,0x819340bd1818f46800,0x98f190006064d1a281,0x4c5a005099310017a,0x187ac80098f1680135,0xe9a05e8ca07a80189,0x3d48f400c3d5a00181,0x78f60060c59eb3a400,0x43032600390c149820,0xc8624202272189080e,0x862520b90c3c848201,0x5c8eb046a255b605c,0xc80181934183965ece,0x44b187a84c804c7884,0x68c149a00183967a80,0x4616400323184d0009,0x98f118b8c1da0220c1,0x61645025a30f50025a,0x2281818c26800606bc,0x444c6121040060630b,0xa13184c40]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 78 329 [0x83819ef88181c80c4e,0xa687b91c8ce47287a3,0x61302664312199e28e,0xe8ed723b4b683edda4,0x3c3c91c1ca113118a1,0x923ed2da06da406132,0x81c91da5b5c46c0687,0x65323ed287e1]) (by decide+kernel)
def stopd6_2:=stops 40 [0x401318484026314131,0x851a7a800ad1861250,0x1849400c087309a001,0x50e30400624a1c2006,0x3171849670200612,0xc70460eb0e30498eb,0x134103151dc18e60ab,0x224b380243d4400189,0x4d4f5181165e8018a9,0x81934003022cf50030,0xa088f6012263c400c4,0x606b9ea0063cbc92,0x63c2c1964017931e2,0x6160c9a002c1932600,0x26a0988050593262a0,0x1bf2600060d99ea00b,0x4c78800cf4c788018,0x130579c23802638470,0xc4892881c00624a0,0x70509d63802269ca38,32]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 72 353 [0xdb798793189de6864e,0x604cc8687ca9a1b19c,0x564312b09a4db48125,0x8181e40dc97c88c662,0x184c5c899ef8bb967c,0xe40cef203123f28fc8,0x471501b92dbe59f206,0x1af209c5]) (by decide+kernel)
def stopd6_3:=stops 40 [0x9341514c58881c98eb,0x4c440508a3e8400182,0xf5003081cf500a8526,0xc400c5419340030634,0x92808831524a015263,0xa8018e0522a0800c54,0x45400c1593d4646e87,0xc9a00e898f10031c74,0x7a808c2932623230a0,0x63d06460c7a801836a,0x1918f5011931e23230,0x2832a8005064c98c4,0x293401105264c400c7,0x52e462e347c89c8018,0xb4c788c13b0c7a0020,0x8326833706e89a0013,0x32620035e4c988c71b,0xe7a80185267a807819,0x3c49403c4c78801836,0x6e8993104006]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 61 367 [0x6e44cee51cbe8ec62,0x51d1f9451d1f993724,0x703109b9472d4b947e,0x70321880d0fe44c464,0xbeb730f078818b53b4,0x7537248fca3f20e8dc,4]) (by decide+kernel)
def stopd6_4:=stops 40 [0x31c064540380c9931,0x82167a8018e05c5315,0x6384540384c78801,0x80064c98a80c98f104,0x3261ea1ca0061ea0,0x83032e3d4400181934,0x61354d000c781af2c,0x7964003035c3268006,0x503035e4d028c00c0d,0x40c0c9a00365181930,0x340a3040060659028d,0x3400c0c9a14a801819,0x5fac811a006064502,0x140c0c17e9a0018f03,0x18526193418f0a064d,0x8949000c1b70c9a00,0xcb22818f0326831e06,0x63c0d5964040063c0,0x1590c9a0c8c1ba2680,0x29a0018e037455000c,0x31c061715c0606e811,0xf0c9a0018185c53000,0x60610b4d06381a]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 89 377 [0xd1e491f9da8e062472,0xb123bb92e342b11891,0x889a4c468b6332b945,0xc59ef88991da2d98c5,0x4d6476a7b6d1328b38,0xc9cd9ef883aeb0396d,0x3cb099ed90c40c3c81,0x36efbaed89d6acf723,0xed8988f58d588ed913,0x40f5336db0481]) (by decide+kernel)
def stopd6_5:=stops 40 [0x6380c8a0c701822534,0x864d010018e032a8a0,0x40030314ca6800614b,0x6a401818f40041218f,0x681ca006064d200c0c,0x1000c2be9a00181a62,0x3031a5c000615f3d0,0x197268006063498020,0x26864d06065c7a0218,0x8f1003030dca680061,0x882001b29921003769,0x1004c2969096f804c7,0xe0061e218e0800c4c4,0x2b531e22720131e218,0x60131a20130b79e200,0xc00098d1800131e241,0x870804c78800874c78,0x310c70058863820078,0x262200263c44020099,0x63c40265c788200997,0x58531e20322]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 114 304 [0xdbd75064407106482,0xc51b67419301d1064,0x10648d418f00c0ca0,0x98019701960195018b,0xf6c18c018235055c1,0x67419a01edeaae0cc8,0xc28ae0cd1b60cc8afb,0xcd9ced83266a0c680,0x3b60ce80ce1b7aa3ea,0x887833a03366d83387,0x160019f019e394705d,0x4034223827c43c1a00,0xd19c82c4029c2b834,0xd280b29c834802c672,0x300b300a000be866c0,0xc01c8348034e728e0d,0xb780bf80d408e0a080,0xbf20bf80d488e0d280,0x2ce028403022]) (by decide+kernel)
def stopd6_6:=stops 40 [0x400a6ce50110a6ce5,0x400824e50110824e5,0xac418b8f52e10030f5,0x15ab767a86680187,0x18b8f50015a3093d31,0x454f500308fcf50ad,0x16f4f50ff0030f5003,0xd2620020c61ea1c20,0x15f3d67003478ce040,0xa78805c2be7a800ad,0x4c400568c349882004,0x29ea00814b1003171a,0xd92acd9c417600605,0xa595618e0852ceb0c7,0x6431cbb1018e5d8638,0xe282b7e55b62052e50,0x58a08de9562050401c,0xad1dc0113cb51cb825,0x116ac1dc3970cab11e,0x70574bd]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 63 323 [0x3c51f6edc3f6eded9d,0x1af20f6f9060cf85cb,0x30403461720a900d0,0xdc1dded83c8350028c,0x3a0d50f7e6ed5c1990,0xd48cf6c19a01aa36f9,0x419d019c019b0ecbe0,0xaa2c0bdc1a6390690e,0x39cbe1e]) (by decide+kernel)
def stopd6_7:=stops 40 [0xa80381867a9c6018fc,0x200e300c9a00382ba7,0xb404438c12500c311e,0x792c0470a1da70a5e3,0xcbd04702064b0e040d,0x5c768800702258704a,0x9a0f50070a5e494e04,0xa623c4e140c7a003,0x7aa83850f58870a1ca,0x8e50400e14494e14a0,0x287a9c281867a9c297,0x287a9c2823a7a84d9c,0x808e14394a622c4e68,0x103624c001c081af2c,0x20659141c08193400,0x126202204c49082007,0x24200262a098805013,0x401c082de928200131,0x1000e0449001c12b3d,0x1c08b925]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 120 427 [0xdf2240c8f889891cb1,0x90189033389bbe4963,0x2390194c2613238258,0xa26e79236a5cf39739,0x586e60c5cf7cb92336,0xa67720f3d98b9e5dce,0x24264317386131190c,0x62f6d5dce0687910b6,0x3973f3df2136a4ac42,0x298b9276e4b94313b2,0x62a314b1990c56ddf7,0x467315b41b58311fe4,0]) (by decide+kernel)
def stopd6_8:=stops 40 [0x41c08412404706ace5,0x38202769c1011953b4,0x41c089602382026682,0x4f421d408e0f299a88,0xc202623a8724215620,0x896083968ee118021c,0x7cddc0c311e33841c0,0xacf5c07030cf538c07,0x49701c601934c0704,0xc030e71822b80904e3,0x13d08946038c077d15,0xa623c7008d843c441c,0x84c490e0081b126180,0xa638061c2624c70120,0x4160098921c01310ef,0x10702624a0724e043a,0xe042013b446038112c,0xe039a0f5c070a5e494,0x8c39c287a9209c2872,0xb01c28929c283be7a,0x301c081af2c8]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 120 460 [0x32de4b9037252818a5,0x262319a573387ee627,0x90ca65d62739dcc4c4,0xdc2623018cc466c575,0x4e771890dcee7518b9,0x56373cee256d4a1fce,0x2462766317b59889db,0x94c5cd189594dc96b7,0x38562311196f3df711,0xe9a05bbf06c4c1b33f,0x6a566e79f0c0bfb620,0xe41a313fb6b46e79b3,0xa343b63df2]) (by decide+kernel)
def stopd6_9:=stops 40 [0xe040cb20c39c081934,0x892603810d4d250580,0x4c0702100a4a2301c0,0xc41c08960838108352,0x3968ec7c20e044b083,0x888de22c700ac47888,0x42960e49c2e4160c47,0x3b845a1213b1f08082,0x3b84301533b84108da,0x49840421339845a153,0xc20246d1cc88404884,0x3f430cb79c20244224,0xe840d79260fd5c52dc,0xe840c93228840c7b07,0x565b87e845c739c107,0xd9ce203f421cc1fa2,0xcc884040df4983f422,0x9c20206fa4c22d06f9,0x31dc1022caf1168ae,0x481926001022ce7089,0x6b8439c004]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 71 427 [0x1b101f301e901da0b5,0x580f81df07d007a8d4,0xf680fa80df80f880f,0xf99a83e603ec020e88,0xcc3be0f700fa00f900,0x3de03b633f30734941,0x6883ee03ee73283ea0,0xf3074407e00740965e,0x7ecef83f46a0fc9a83,0x807e407e407f407f00,0x3fc03f803f64bdf07e,0x83f07fc7fe3f459f98,0xff]) (by decide+kernel)
def stopd6_10:=stops 40 [0x389fd02dd4042c1926,0x71c0181cfd8100608,0x15e3981039fb026041,0x40c77760410321c38a,0xbb00d06b840ab2bc70,0xb7ed10a1cfd8a063d,0x2978e71c00a1ce6d25,0xb68286bf609b286bf6,0xa7ec38a1cfd811439f,0x819463690818f61c50,0x930e0010324dd81000,0x4c0020559cfd840008,0x3b840e0073f6101082,0x26100023049840cb84,0x604118064384046041,0x1ae2ba50b70818618f,0x1ae136c0a1ae136018,0xea08004601946d0c0a,0x30c316e01d0ae9]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 42 512 [0x3891f8bad923f371eb,0xcee54c4e030988d13,0x96f51f9baf22623298,0xb6357ba036a3f13129,0x36e88db]) (by decide+kernel)
def stopd6_11:=stops 40 [0xce7177a057c200c0d7,0xcae002ef40e700a05d,0xd0893081232b840c5d,0x4cd000b1844989000b,0x9480011266800204ea,0x480841262420004498,0x80818ee24202104989,0xa1340011260831657c,0x68a02064982f420639,0xc48439e400081926,0x79c0044982f425039c,0x224c47a0021ced0,0x8b39c5364000892889,0x10ee44224044380041,0xfcea1551010ea14d10,0x40e71c0048ce710106,0x804532dd14c7f1c246,0x5c90a287b008824673,0x50b7245031ec480683,0xa04e96e2c6]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 49 521 [0xa1fa2881b91f90fd12,0x11988d8c1c9c3f358b,0xc06e4d030987e0623,0xcace061f820604b9e5,0xe78c0637cc48a20b3]) (by decide+kernel)
def stopd6_12:=stops 40 [0xb92d050d72413650d7,0xc7b121c50e72883e5,0x2dc909c8008930b184,0x207386d8048738028b,0x8dac7f0db0c5f06da4,0xc36c04439c36c0063d,0xe7006d65b805c92d,0x40e70db0400e70db1c,0x10ee0db0440e70db1c,0x4984000829261012a,0x3a16e51200b7101051,0x8e7091831ed18a16e5,0x1450d7286d65bc4091,0x43a287ae81450d709b,0xae8a0619eae8a503d5,0xae8a08e9ea136e8a1e,0x1d040d796475a0a1e,0x1d040cb22874103268,0xe84acf5040]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 20 529 [0xf9d75e75035984d862,0x532da5b79069f20]) (by decide+kernel)
def stopd6_13:=stops 40 [0xe822e494400741124,0x8b41e277087568ee0,0xaf09b0c327c4042877,0x10b2bf408e93e11e50,0xc7704985788285f14,0x2063b82061353b8404,0x6840c771ad862b835c,0x817e77046840c6704,0x1218be0817e13a7742,0x4840c77420410321c5,0x8f0818ee28b0c5f0f,0x13808190e081842cee,0x87704985f072842f8,0x24c3b8206987707282,0x360410325812615c08,0x20818d254801040c95,0x15e40637840c372770,0x895361000225802d,0x8040]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 69 532 [0x1fa226231d33198812,0x34baf92c7a2dad96a,0xf347fad98a1f94b2eb,0x3f1363a640634dc643,0xfc87eb0d1a448ffbe4,0x6326543f70fdc26230,0x32c3466efa755cace6,0x3333abd54cf6a2]) (by decide+kernel)
def stopd6_14:=stops 40 [0xc2022e3b840008692a,0x896080168ee0012d1d,0x4c3b820c215d384000,0xbae1dc0864421dc202,0x22e3adb0008692908,0xdc5ae10af08b8d1d68,0xc3b8294215e1171289,0x88384281af24c1174,0x220fa02063d826c100,0x9ce082140c930201a0,0x942dcdb4a16e10a0b7,0x5171ce200042893095,0x5090cf50d70850e708,0x4287a84d8208510708,0x559ce0b40428838c78,0x30cd71010a1cc10a0,0x281ae136a0a1ae1360,0x8e9ae11e00a1ce1365,0xa1ae00a0859ce0340,0x51a]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 100 542 [0xc22225c6110888fca5,0x930a67e8223214b699,0x32bf42659287e3f592,0xbe1121aefb1bffe3f0,0x8943b608943d6dd637,0xb04501a1139df08980,0xeab1ab1cb6db044a16,0xa4d36089808901fa3c,0x389f08a008a808a008,0xce0e6ed9ec6ada2c11,0x1158116066d92c1159,0x6c1170112811680fce,0x4011501168117862d8,0x818c7f82c11705ac11,0x97ec11781160114011,0x6bce119811905ec118,0x4a11a0119928468]) (by decide+kernel)
def stopd6_15:=stops 40 [0x285be80c5be82940d7,0xb71e7285bb8285bc2,0x281ce4a65281ce10e5,0x28b8b71000a1ec1c25,0x42dcdbca16e38250b7,0x36e50b7455285b86b9,0xe8281866b86188e96e,0x26c30cb709b281866b,0x9bd05b84d9411d35c,0xca12196a1365090cf5,0xc26ca3235c26c11435,0xf2823a739299411d39,0xa0a08e9ae11e50a708,0xd8d574143db408e96f,0xd463f4143d74143593,0x6799abe828798c7942,0x673ae5e82873e82884,0x50d72821653e82821,45]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 76 304 [0xcd3e7e7082408402e7,0x236023539e4de37ff,0x3a023939c1c2380237,0x423a023c0239023b02,0xd408f408dc97908dce,0x7e708d808f408d404,0x20212006847e5308f8,0x804860484048073848,0x47c048c048a03f3848,0xcbc24301d3e4184840,0x2440241023f39a7ce6,0x240123809b92f32fe4,0x12281]) (by decide+kernel)
def stopd6_16:=stops 40 [0xcb75cd285be828c8d7,0x6ed8a16a20a16c502a,0x8931418d2dd73ca1,0xe59078400439878410,0x41e128086bb6040026,0x9c1007011078408004,0x73880010324c0024c3,0x4c002061354982065c,0x4040d7926001ae1032,0xa0020649801ad86399,0x2fd2608d0010320c11,0x817e13a93420010,0x240063d94040c17e93,0x44a4c10374089498a,0x651a12808191684103,0x7a40040c9342040020,0xe002064980145863d8,0x5a4c10304484ea4c11,0x380818225260010308,0x7010328ca1c040c8b,0x8010318d0020639810]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 104 582 [0x3720e507761b92e652,0x7f6856d41130fc812d,0x61fad3489d3bbe5df2,0x87eacd2274463488c6,0x734a2d887e69018a8d,0x87e4869962a6e13630,0xda899c06434ab31a75,0xd47eeef973ea86e7d5,0x5a7cfa96a406af6af6,0xd2319a0d26c66977cb,0xb9cec60e093]) (by decide+kernel)
def stopd6_17:=stops 40 [0xad08192636d0818f6,0x2064994040c5c69328,0x43d94040d592604a0,0x1971ec0024c3d83940,0x698930728200112608,0x9873020012624c0020,0xcb1360400206590004,0x80040c696240080040,0x2065c73020819724c0,0x2061b94987042063d8,0xb8400439c010194e00,0x33400439833400439c,0x11f8439c020e8439c,0xa0021cc18b00004498,0xc711f8000224a18,0x882862c00011062d38,0x8932812b2dc47e0000,0x1cea022e39c3340280,0x5b8800a0224ca05842,0x5049802e896e256186,0x1fe0021ce1fe002]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 96 619 [0xed8d6adf340c9f34b5,0x2a37997ea61a8e5887,0x7e4c1d3174e1fb987a,0xe6c169562be8ed8ad8,0x4466336d44c6efb94c,0x15bec406132ff446a6,0x36556980a4f9aaad30,0x523ceb92df4b3a2963,0x825d2c3f2fba3cf29a,0x75236044c5ac3f25a8,0x4c4addfd47e0b96a3f,0xe53aa73ff23604]) (by decide+kernel)
def stopd6_18:=stops 40 [0x4000941260ff0010e6,0x10610f69c200044d0,0x2005a39db080011250,0x73ce1000224a02d14e,0xc8d840008920008308,0x2000448a708040022,0x22e4984000869224,0x4b4930200106112610,0x168e60012d1cc2000,0x20c224d38400089208,0x931260010610e61000,0x24c0800c8844984000,0x4ad800434908008bae,0x6800045c91b6001172,0x2d708738008b8d24,0x528439c0045c4a293,0x10954f6001174c4980,0x2b440a71035610e600,0x101081a48900808412,0x3b845a207304b440e6,0x404101]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 134 639 [0xfe8a2dec661f97dcb9,0x95c901b1a248a775c9,0xd16b123cb2b72c8d27,0x62c426951e5c89ff01,0x10fcc5884d2a3cb894,0xa0480c3f1311997a53,0xc8e3244ac58b9a44bf,0x270188d6ac5dd14bde,0x347426852a14a27381,0xdb5d911fb47464d22b,0xd8511a5588c591d8bf,0x77680c3f776887e92c,0x77f947655662292581,0xb6c86ca2cec522b29b,0x6c6bcc3f030fd0587f,0xccb2a329975a8fda9a,0x655232a3]) (by decide+kernel)
def stopd6_19:=stops 40 [0xb88ca95e2ca10204ee,0x900808950808102771,0x80885221010d2548,0x5080a708752e98de89,0xc804043c85080b9087,0x2b8405ada3b820d695,0xaa77080835a7722b84,0x1168ee106e65708b41,0xee093101070d2a093,0x3b874c404f09508b5e,0x3b840409f3b84041c5,0xc201040e74384040e7,0x41039d0b041039ee21,0xf900808953eb457a00,0x9f04b4773e1010d254,0x7be40202214f845a3b,0x4221c203d421dc8b23,0x5820f509710e10083d,0x2024a4290020f5088,0xb468ab4168ab4]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 38 664 [0xead6b06185d5ad68eb,0xf1513ff1f933973742,0xf07033b552eb77680c,0xba033bd40678e887e3,0x1195195d]) (by decide+kernel)
def stopd6_20:=stops 40 [0x6d15648f68ab9d68af,0x9008b477081132bc91,0x8ea1168d1dc8045a3a,0xd25482708089508b46,0x87720106ea754e1010,0xa750824708750842f0,0x5a3aa704b477080848,0xda3b82122da3a891c2,0xda3b84123da3a84123,0x5a3b84122da3a84122,0xe19dc3a622d1dd384,0x899dc2020899dc22d,0xad844a8408995d384,0x79a542056c21d5384,0xdcae10103ccea9c202,0x85d52b8421a95c210,0x99a0e0c770845b0877,0x62417a18f624d003c4,0xbd09d2dda0e00192]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 84 641 [0x8853c17d9f99228f32,0x11e4bf08508228b3ca,0x51e68851222b59c285,0xf25459d9c28a110650,0x429f110a7c0a7c4429,0x585730a840a800a308,0x3851c051a109445522,0x2147982c8854605443,0x73042a039852005444,0x338524054205220546,0xf8fe50a68670798536,0x3c582a402a439171]) (by decide+kernel)
def stopd6_21:=stops 40 [0x6811e00e71c002f4e7,0x2d07004949481c0107,0x3801ce3801bb9ce2f,0xdb4579214d9001159,0xe17b18b70017aa8e71,0x8e715518b2ec80c315,0xce70bd7818e7004061,0x7a5bc800f0e700f080,0x148006bc268a0d7841,0xcb71890c5baeb802de,0x539da0f18039c2f421,0xf3c45344003d5a0011,0x314d003167a8a6801b,0xa2c84f95e2aa0062cf,0x60403924220100e491,0xcc8220718cc820071b,0x8664119688402e4858,0xc823c65b605c8f2128,0xc829465be19904658c,0x10332558c]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 45 676 [0xe559a56a8dab750f52,0x31b9314062668899a,0xb52a749ec4bd2b3406,0x542950a366ce83af24,0xd461ff659afb2fdb2f,0x16a25f94e9d97e]) (by decide+kernel)
def stopd6_22:=stops 40 [0xb2ac665215609764ab,0xe207384c8e0073825d,0x3965bc2099006b84c8,0xbc346d15625f68ab0c,0xc738008b3073845982,0xa57801b3307380203b,0xab30578e0c60ee1c25,0x70012d39c58c4b4b70,0x6f260e71c00318498,0x8e00612508f0060e70,0x2d8c5b800ab30738bc,0xc48c60e70036a60e71,0xb8c4c2bc38c1007492,0x183ac38d715e203183,0x941835c294c15e817,0xf4803073c20400c20f,0x100031849801898738,0x3866803073865c60e7,0xf180307]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 48 343 [0x27e11448df6caceb51,0x2aa1c3d7eebf75fbf4,0x7f0feea0ac9f757b93,0x7c387a842e23f698fc,0xc82be23f53e3f1fc38,0x3eeb]) (by decide+kernel)
def stopd6_23:=stops 40 [0xfe00c1cebba1c200e7,0x1000c24a1c60171ce1,0x20cc1cf384003092b6,0x2e3092b60068c24200,0x53073a000b8c246d80,0x5ca55822e53c65800a,0x2027cc1dc0977caf04,0x164d0b4c2f8421c95e,0x30f60010658f69c200,0x8b064995160c77002d,0x494f508b2c18f600a,0x40054770800a8e7100,0xee10a881cc2002a398,0x22cf6101165f4e10a8,0xd13e67080091341000,0xf50024a1a278801250,0x98978459760049422c,0xc22c344bb0025e1167,0x754116578008b0d13c,0xa822ce]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 46 678 [0x7411fa25a9fe8f34f9,0x70f45187d7b23f51da,0x53d0fc7e7f8fc0c3f2,0x8f26e48e89bf29ed72,0xc3a70a81e40dc97c0c,1]) (by decide+kernel)
def stopd6_24:=stops 40 [0xae11618b700e822cf5,0x8ee004aa58f6840121,0x31ec380160c930e2c1,0x31ec48006b9ae8ba58,0xc5831ed1af16e2c658,0x58326801d3c2c19648,0x60c770ac960c772874,0x1aef0e70e52c5f0479,0xd4160c93425058d700,0x926005cef0b0659028,0x2650f0b06499e16281,0x94160c8b001592c19,0x82c191608f0058324d,0x832e3d83940163d943,0x6c03f1e23825831ec5,0x6e0045d71ce22eb8af,0xc498ba470039e30679,0x20638e01b0c7103802,0xd8bc26ba2fec27c76c,0x45fd86b80]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 12 362 [0x5004a41be41ff08db3,0x1aea9f7785]) (by decide+kernel)
def stopd6_25:=stops 40 [0xd86f640f601b0decf6,0x37dd840f6006fbb0f6,0x6e2000679ec2033cbe,0xc4d04004613d833d71,0x524c210ecbe9c2002,0xd24a2070a2093081c0,0x3823c7380c67881c01,0xc770e98579488e2bc7,0x5c31bc392063b840e0,0x31c18ee1c1af1dc483,0x4823431bc8c618be0a,0x38305f9dc49e05f9dc,0xe705d618de1cf031dc,0x53b87380c670e7018d,0xc3b8a447063b870613,0x5593e38b6c31dc3834,0xf1c14a578e08b2be00,0x8938dc191680382acc,0x3b70639]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 44 681 [0xe91ffdd62f0c0c46f5,0x17d642fd0310bfd245,0x8985fe93f56e2e2e06,0x558bad923f1f8185fe,0x16a062d]) (by decide+kernel)
def stopd6_26:=stops 40 [0x40e01b9263611c00e7,0x8e01b9261c03724498,0x635c700dcbc6931b0,0xacd71c01c0641c58dc,0x70638e00e0d700e0b,0x488e0073860ab2dc70,0x103800649870098739,0x7060ab39c700481926,0x1af24c48006b86458,0x63d828c7000c930e0,0xa4c4823400645918c0,0xe00182fd262401e05f,0x1e0649893c0c112930,0xc8b127035e19161c0,0xc49c060894580382eb,0x380380c830e00e0322,0x9cc5b218b6250031ac,0xa4c3830559ec383044,0x488e0019261c00309a,0xb6c324c3800698931,0xc200d71c182ace61c0,0x245]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 95 685 [0xb5137ffea06fafff52,0x47f0f529eb51316dd4,0x22a6b52317dd496f5e,0x4d701bcc3f237eea06,0xda819c53d6aed4b3ad,0xeed9a55d131888df74,0xc5d56da19e9ae627b,0xdd68d66fbaebb66634,0xdd2dea3f1fd1b4da97,0xa613118cc5a979445]) (by decide+kernel)
def stopd6_27:=stops 40 [0x3c01c00c71c27200e7,0x1791000f50ff08f007,0x80002acd71c00924f1,0x40e00928bc881c0125,0x459ce3800419cf38,0x1249c23800749ca38,0x529ce3833401ce38,0x6b4af80380055a0e38,0x71249d62071bf9d638,0x70799d62070ad9d620,0x14286788a88a196220,0x31433c579450cb1173,0xdf85c96e82f87c8217,0x78192619b7818ee2d,0xc06ce86bc6d84f8cd8,0x7c0051759ae0236c35,0x62f80064653d832329,0x10005268200463d844,0x53a578815b147d4e,0xa74a7]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 37 700 [0xc5f41601cf3af3f752,0xdbb36a3fc30582727f,0x857e6dc3d79e42c039,0x302c202c139858073a,0x17d1cad82c302c202c]) (by decide+kernel)
def stopd6_28:=stops 40 [0x7388284595e53a40a7,0x20a006d4e710500116,0xf919e316e20b1231ce,0x457800eb8c7b075c62,0x2a8a7003a2a8e71d15,0xb1154639c746316e3a,0x515ea9715e01d0c69e,0x100546b8c6862dc585,0xf0002a31c4e402a39e,0xf5002c2a8e700a971c,0x72be23a8c7aba8c18,0x1a6313f18bb4be29f2,0x8be8d70be1b52ef2bd,0xd3d8a7c01039ce1ef1,0x635ca7e24639c0462e,0x73801b52ef39d1a404,0x60c6bbc8c5bc48c36a,0x4e6316ee230635e14]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 15 708 [0xc67754a91032a94477,0xa956a0620316d]) (by decide+kernel)
def stopd6_29:=stops 40 [0xb800f78c7b008d70f6,0x451aebce00b71618c5,0x747aa874e0322a017a,0xd064d003a987a87280,0x80747aba0cb8f51001,0x83747a87f80747a866,0x426a4f807414a7a800,0x78e6862bc35c2749f8,0x518233c7346f1cdbc5,0x8a549f0a31e92be10,0xee0a3985785184795f,0xe93f082349f1014618,0x7847846bc0c6784684,0x423431bc11b309f08d,0x11e17e578e6bc2bc31,0x15f0813c33e10db93e,0xf06e4af10f031dcf26,0x210ac93ef03ac31dc]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 38 530 [0xf923a8fb79253699ed,0x702c719b3085487ccb,0xb0860a47ff55aba42c,0x20d61559ac21935bde,0xd61641c8fd10b]) (by decide+kernel)
def stopd6_30:=stops 40 [0xf17c73fa13e39e189f,0x57c21018de85309f1c,0xe08f08f7018cf08f98,0xb827c23c6cc31dc11e,0xec4380c6f38984f8e7,0x130bb0e5345da00e52,0x31f814b30be3530bb4,0x6347d201018fa6c20,0xf6c18d1f2d835c3f04,0xbe1b32f32bcbc4454a,0x1b12f9b09f97a204fc,0x1014a5f08001d27e00,0xc3f022ee17cd8644bd,0x1165d852dc2f80074d,0x3a4d1f211668bb40,0x25f0529a2ed0052976,0x455715e14a4a]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 31 538 [0x39f7eeb1feb0b20217,0x9021e162a0874d6416,0xca05e75fd58aa9a42c,0xb2c4fab99ba42ca02,0x6b0b24]) (by decide+kernel)
def stopd6_31:=stops 40 [0xf0a546b2ec294d8cbb,0x86b950cc2f8294454a,0x639e109d8635e16ee,0x803d5c09d8635c23f7,0xc9a2128f0803d5b0f0,0x2682002f59ecd8400d,0x6bc20026a6bce10037,0x7501ae18d7001ae13a,0x70039b78e70039a18e,0xb784a2f1ae00734a,0x8020f0828d41aebda,0x1ae1463d200e784146,0xdc28c23c01cf08a540,0xc93051809873af7802,0x9c28c32e39c4051800,0x5e10468035c23403c3,0x846a80c6b8468009d3,0x3403c31c23403c0c83,0x3400645823404c35c2,0x5cd742340064543142,0x468c4863]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 53 713 [0xeca953ffd42cb09993,0x6681669a859873fadf,0x1c3f6a8b5e2ca35721,0x3ea2523c8fe1ea6f0e,0xe82ce1258dfb587ff5,0x4c2d002cf142aeb650,0xb5a1e1679d2c1671,0x1caca0d24b43f9d82d]) (by decide+kernel)
def stopd6_32:=stops 40 [0x84a02fcd70039af0e7,0x800db9ae11e002fce7,0x10200f10784a1e1af0,0x818d7d310401c3c41e,0x3c0c73a0abc0c73807,0x600f261cf01e0631e0,0xcef032e39c40078192,0xf03ac324c01e0dc9,0x1e1af9e200b9c6dcf5,0x38800f0e61001e1ce0,0x35e146e86b805f1787,0xb8ac8608939e100159,0xb801cfe86b801cf0c6,0xd785d0224d70039e4,0x3862de1400c6bc00dd,0x42000645a100986ba1,0x5e108006bc20cb8d78,0x9c23c03835c1005f33,0x847809873847860893,0x23c0380c83]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 76 677 [0xb4427289ca0b389b62,0xaa0e42d33be1691df0,0x3558cd0ad046e91ca0,0xd1042d61e85aa05a82,0x98169016892f28cd0f,0x94b691f94746293e16,0x6c0162016b9f747947,0xb2058805b26baa2f41,0x6b2ec8b505b405b005,0x8922c16d926daabcab,0x16d966d1edab99416,0x1f859c6ba85b872157,53]) (by decide+kernel)
def stopd6_33:=stops 40 [0x366192608f00e0c7,0xdc1ae11e182ace708f,0xd35dc04484e9ae0073,0x4012b861714c600609,0x2bb80c8a92b8d7863d,0xb8a26a0bd5c0644d41,0xae1842c224e750e030,0xbb80c112c90780e031,0xd71001c06458038986,0x2788e0b80c6bb80cb8,0xc4b8800e0d7004ae2e,0xc58018f616d0c5bb85,0xc00cc8c711f8018f50,0x8b6c00c6bc00c26a6b,0x1ad0340635e006986b,0x9ce23f0031aa18b003,0x85ba81912dc92c3044,0xc7027b066a80c7b289,0xca06e4b75029e5ba80,0xa11bc31eca11b431e]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 117 733 [0xd5ad40c26e7eea5b75,0x6da89a0aa432fb7dd4,0xb45ca9b5b7aea0deff,0xda81a9abfdb29946a9,0x4bab3226e6f0df2c46,0x721d12348edd55fdd9,0xaa431dd1242962a373,0x89b52d7dd8b5c51d94,0x6f965328a0d4f1e7fe,0xc6c723d2b97bb29740,0x7652e9ff037cb29944,0xe340c462166353572f,0x6d8c8db557627302ae,0x1d7e5b5fae6055c8df,0xc7]) (by decide+kernel)
def stopd6_34:=stops 40 [0xf610a031ec1caa0b7,0xd618f65049a5ba80d7,0xca00f5501ee18f6501,0x68f3401ca00f36c1,0xc316e1ca017d4f50e5,0x400261e6d804c3d420,0xb800a5987b003530f3,0x4c9b08001934083985,0xd84000c69324020006,0x7b4e100032682032e3,0xecd8006b89a080830c,0x3d5b000c69310cbae1,0xc68f3401971e6d832e,0xa50cb8f613f5c5b865,0xe4aa18b72a10cb8f60,0xc08007ca4a8e20801c,0x7067a88fc00151056,0x79e68e619a00f30cd0,0x7a866ae2dc334012,0x4290cd]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 76 744 [0x314b356988dcdf5c75,0xdb8c5e6d17d7ab7bb1,0x9fb18513f9d79896bb,0xd5f7a773892b6bb66f,0x944debf78bbb019f7a,0x6db37af7b1be7c5b6f,0xdd650a37d6ca8d1bed,0x1b57275986e9d6ba97,0xd4ba5b9d76f927f3]) (by decide+kernel)
def stopd6_35:=stops 40 [0xc19279e219a3c600e7,0x5007a8023f2db39c01,0x7a862c000c90711f0c,0x10c51c00e728f0c500,0x18b00022a23e00bdcf,0x20e51e18b00022a23e,0x180017dcd50c580380,0xbdd1138511f80011,0xa52dc78c2aca711f80,0xbb4f60010e8ea7b280,0x3d894c008a9ce0021c,0x10e70e7b07f80087,0x788011539c21c634b7,0x3a210e5b80115ac739,0x873d800d99799ce,0xeb0873d80043dc3d84,0xa8cf60010e1ee7b000,0x1d02dc53e816e1fe00,0xfe00f54770ff007a84,0x9f9ecd8012c9e285a1,0x9f96cd8009f9ea2000,0x3613f2d440]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 54 633 [0x65a85be1b2476f9d79,0xe6353641728741d753,0xd9bc7b7a85ce6a6c82,0xbbc0bb8d4e82773be,0x42f002f102f102f039,0x1c2ae7120bbc0bbce,0xe42f3350bc8e428]) (by decide+kernel)
def stopd6_36:=stops 40 [0x68006c4b610006c4f6,0x361001319c200069a,0x3a4f56c2001a4c5,0xc0020cf510003a4f41,0x384004c5b081c01256,0xf34c670800693141,0x802468000419e62010,0x3491800833479a0103,0x716e2000529ec20700,0x29ce2010013149820d,0x4a685d20801ce2000a,0xce100056d319c20007,0xf33c6708001e698,0x3804c3d67000833d44,0x52d259c2064c024b,0xe7008621067ace10,0xb8b76c00644f51011e,0xa6e1e80022ee1ec322,0x94d1e200296e1ec003,0x459ead800689e2004,0x8000459e6d80]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 80 756 [0xe51e41e79213118b92,0x6df3cad34d73cec8e3,0x2dcaa540edf3c6ca95,0xb73b7cedefb6dc7b5c,0x6b2fcf64799796baee,0xe6ce47cd6e316bce6b,0x8da80d9ada89b3dbcc,0x96c8ea7fcdb446e4ff,0xe83b60fdf38edac6d5,0x1b85a8]) (by decide+kernel)
def stopd6_37:=stops 40 [0x40003a4f10011668f3,0x1d2b8f5001d268f1,0xb066803d5b005c6931,0xb000a53d5b0024f3c5,0xa53cd0066803cd,0x529a3cc33401a3cd,0x1155c73800a52513d8,0x4d8cf30014a8927a80,0x539c0052a359e60029,0x73802a1987b000a511,0xdc53c30cb70028a712,0x796e29e13a5bc214f2,0x2028a738d8902db40a,0xd7e46f2028a7127388,0xd1e46b4af448040e42,0x7d20101da751a1ad2e,0x8f595e8f6378821534,0x1ea6da0101ce6da3d,0x1146c4be9c3625f201,0x84472f9]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 54 763 [0x3db0793674dca0f24f,0x44ac5b7cc3b40c9fcc,0xec4f66cf03332f3423,0x64697188f3a3ce84c4,0xa47ac9607a5697f92a,0x6e79d9b9e78691eb1d,20]) (by decide+kernel)
def stopd6_38:=stops 7 [0x840ba9dc202a46f4ea,0x30f33ac40c98ad9d73,0xec12fe956bf63d8819,0x5ff1]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 8 759 [0x44b9f25f2465]) (by decide+kernel)
def stop_d_6:=(((((stopd6_0 ++ stopd6_1) ++ (stopd6_2 ++ stopd6_3)) ++ ((stopd6_4 ++ stopd6_5) ++ (stopd6_6 ++ (stopd6_7 ++ stopd6_8)))) ++ (((stopd6_9 ++ stopd6_10) ++ (stopd6_11 ++ (stopd6_12 ++ stopd6_13))) ++ ((stopd6_14 ++ stopd6_15) ++ (stopd6_16 ++ (stopd6_17 ++ stopd6_18))))) ++ ((((stopd6_19 ++ stopd6_20) ++ (stopd6_21 ++ (stopd6_22 ++ stopd6_23))) ++ ((stopd6_24 ++ stopd6_25) ++ (stopd6_26 ++ (stopd6_27 ++ stopd6_28)))) ++ (((stopd6_29 ++ stopd6_30) ++ (stopd6_31 ++ (stopd6_32 ++ stopd6_33))) ++ ((stopd6_34 ++ stopd6_35) ++ (stopd6_36 ++ (stopd6_37 ++ stopd6_38))))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 stopl6_1) (LevelN_append stopl6_2 stopl6_3)) (LevelN_append (LevelN_append stopl6_4 stopl6_5) (LevelN_append stopl6_6 (LevelN_append stopl6_7 stopl6_8)))) (LevelN_append (LevelN_append (LevelN_append stopl6_9 stopl6_10) (LevelN_append stopl6_11 (LevelN_append stopl6_12 stopl6_13))) (LevelN_append (LevelN_append stopl6_14 stopl6_15) (LevelN_append stopl6_16 (LevelN_append stopl6_17 stopl6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_19 stopl6_20) (LevelN_append stopl6_21 (LevelN_append stopl6_22 stopl6_23))) (LevelN_append (LevelN_append stopl6_24 stopl6_25) (LevelN_append stopl6_26 (LevelN_append stopl6_27 stopl6_28)))) (LevelN_append (LevelN_append (LevelN_append stopl6_29 stopl6_30) (LevelN_append stopl6_31 (LevelN_append stopl6_32 stopl6_33))) (LevelN_append (LevelN_append stopl6_34 stopl6_35) (LevelN_append stopl6_36 (LevelN_append stopl6_37 stopl6_38))))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:1527=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 302 302 1527 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=1527) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x1833a78dd0030674f5,0xc38b3d400ce02934,0xc15613400338064d0,0x18c0fd00303584d00,0x5d850b02ec00c607a8,0x800c08968c285eb04c,0x9341850b50030a1ea0,0x224a002263c400c081,0x26a0140c089a808830,0x7a0800c08928018128,0xeb043021e43460f29,0x23f820898eb041421,0xdc2010c08973018fec,0x3bdb0218112d103021,0x8293c683151dd38104,0x30bd680060a4d1a001,0x181934900061fa17a,0x2f461ead00263c5a0,0x3400a0626a0]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 160 302 [0x9ab5b49e8fdbda8fdb,0xb4d5a27ed166ad6d7b,0xdf5a4cad879c0ce743,0x3939c6677d9394dce5,0x6c49dc6d64dcf897d8,0x5e73aee771188590d6,0x2643398858cd91719b,0x98ce836aca988d81dc,0x92cf7e1ef93181233e,0x9e1e746ccb5dcd322f,0x6205e3ff92fc24c647,0xe8ff947e464342e641,0xc63fd12411312ceb34,0xb2d44c48899c8bc0c2,0xa9381d1779420ecf17,0x991719a0cc607743dd,0x26433]) (by decide+kernel)
def stopd7_1:=stops 40 [0xb2000c3d5a00194135,0x31772061e374623e97,0xfb41932be406c95f21,0xa417ed0e34af25b904,0x880e430f9e43051f53,0x9977c861e3e4072187,0x20061fa0b90c3af909,0x26461fa1320061ea13,0xca62ec26461e3751fc,0x828c2680060a309e04,0xb461ea0800c3096801,0x63078801818c268004,0x186135011061849402,0x861250030c504d4028,0x60eb0430f184341001,0xfc64cc15e6e23f824c,0x8612d0e30430ef6051,0x3121fd381183bdb021,16]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 160 353 [0xc90c0e2486831194ce,0xf965732394ff0c3c1,0xd072da8eb061233383,0x3e12da5f646509896e,0xe07709884db51db094,0xb0c8ed2343e1141c9c,0x88cd883903addbbf93,0xa0e46c4f392b9caeb1,0xaea1b1465053912936,0x1b5072f63669d0f759,0x98c8c1bcdb4c9a2335,0xadbfa9a198b44e0319,0x8392981296a6464c46,0xc346271ab03c272dbf,0x6461e0dee5563fc3c1,0xc72c09eb7209189c2a,0x392fb81850]) (by decide+kernel)
def stopd7_2:=stops 40 [0xef9c90bf1824a90fd,0x6243d400c487e8c549,0x3d52262ec285217600,0xc7880185832680065e,0x413500a06164d40164,0x3f1e20067e3e400c2d,0x1819e7a8cfc78f9003,0xb131e20062c0c9a00,0x94700187a920098f10,0x9760060579ca3800c3,0x8e4c5d8e0a12ac7050,0x81c7f4c15e558e4c55,0xaf1c3121de2070c3bd,0x3523c4544616a39134,0x25551fa3025521fa01,0xc149135103051fc30,0x3150a4d42845243ec0,0xa15428fb00]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 124 396 [0xdfc97c88dc9034835f,0x9c0e2463323963f6cf,0xdf72e712797d11a719,0x398c4ef277929881c4,0x84c46c313bc84ce633,0xcb5dbb7f646151d898,0x9c2c581b54662509b6,0xec9336d9199db646d4,0x3a1895331b926317c8,0xf25f33024a33406133,0xc76c892081b12d48c4,0x191d1396075136b9fd,0x17c913962f9d8]) (by decide+kernel)
def stopd7_3:=stops 40 [0x3d400c547eaa1498fb,0x5262ec28551760062a,0xbd191851fa0862a3bd,0x743d400c15d1351918,0xc8c7a801918526a006,0x141935003370a4d000,0x2293100305064d000c,0x1e20060a4c98801814,0xa4d404418293500293,0x47f0414228fb040060,0xd004125eb058a27d82,0x5e82002be7e880030f,0xa3e4100186939002be,0x18b8bd043171fa0061,0x88cdc18f400304ecf5,0x80066e13b4d006e4c7,0x606bc9a820033726,0x400c787a8018f0326a,0x303744d]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 162 426 [0x6c47eced51af684a7f,0x326b11bee5f727d456,0x6a4b62e4922fc97e10,0xb533122e476036da39,0xdba35b2d89d86536db,0xb6c868316d919acdae,0xcd264717a8b17b646c,0x61621310b14b2cb199,0x584d2ec442c6629607,0xecbd8be0f54744c588,0xf23a8ec15b0f075c3c,0xa38bab920d6e4b3e3e,0x6776e7640c8eadc19d,0x8fa075717255c5c4c7,0x62662d4b176dade658,0x8a656c60e0ea66db23,0x72616e16c59d8a6d88,0x8c5b540a89d9ce696e,0x139]) (by decide+kernel)
def stopd7_4:=stops 40 [0x2006383d400c701935,0xc9aa81818f5001931e,0x4003031c7a680800c0,0x606bc9a0018722193,0x82fd340a3003032680,0xa2680063c0c9a00181,0x268006380c9a00181b,0xe800606d49a00a8303,0x934503031e83030449,0x3100303564d0100181,0x800d94c78820030285,0x801ed4c78804c29678,0x800c4c98804c42e78,0x10098224f1011131e2,0x63c4026a078805098f,0x991e21760131e20802,0x18c1a5a804d58f1009,0x303652500306ecf5,0x182969296f80187a82,0xc225ab078c2d4100]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 258 436 [0x540e700c1be01c60b5,0x3a06d9991dba839e1c,0xe90060744781c9018,0x3901eb038e2b940e98,0x3a4039c1039a03960,0xea80ea18837a1db76b,0x9ddae5badb6839e6a0,0x1d701d613581d40e5,0x60760074cd41cc01c9,0x83b2030754756e9649,0xf7bed82f3dd5da27ab,0x9ce0ed0f77783ed824,0xed00ee8083b86a0ed,0x121a479c1dd01de1de,0xc403c203c00393c1df,0xf19addb039df5a83,0xed0083cc220f280f2,0x83b410140f39ce0f28,0xeb01ea01e93507a077,0xba01ee36c1ed01ec01,0x41c501f001ef01db01,0x110718db07c407c04,0x1e801f401f301f201f,0x801f701f601f001f50,0xc2783f403f26dbdc1f,0xa01fd01fc080adb07e,0x778db07d8d41f101e,0x6c07dc07ac07980780,0x78407a007fc07f807,0xc201020001f83507b0,0xc20502040203020236,0xef507b4d4207020615,0x20a3108240820c76e,0x24d420d020c31d420b,0xdc841c43d29a082c08,0xe720df9ab9b73b627e,0x212021131084087841,0xb59b72b03a80182130,0xb042a0428041e1bb38,0xe042c5d9ab37b58b71,0xedc8432043003aa042,0x810d010788edadc2c8,0xf7610e97610e0ae10d,0x828d410824d420821,0x18821059a83]) (by decide+kernel)
def stopd7_5:=stops 40 [0x2808950624a00a6cb5,0x3d4010496a08054189,0x49467c00c3d401c98c,0xd410019a925011066a,0x30f5009065a804812,0x8c4d40441979351390,0x9ea002b461ea022056,0x6a820110626a0060b7,0xc356000187a9058018,0x61ea0060439eb0000,0x187a880400626a1c20,0x400f504006244d4400,0x2be5a82002be7ace0,0x61a4c50020031310,0xad189a801868f104,0x18b8f5040062e4d410,0x8006643d000cc87a80,0xa0058461ea00606e9e,0x8cf8c3c6e82a830f21,0x861ed486]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 208 542 [0x3b4262796d90346eb1,0x1978a4b6ddb81b6f6a,0xedf6ed82cad13cb6c8,0x3b76fb606656b68999,0x9ee9624ed86c0fb78e,0xad103ea5741c79e41f,0x996d915b14946f56a4,0xc79316386b6c1c81c9,0xacb2da97b6aa607d41,0xad61ea095b2bb2b825,0xea2d4ad88da229a8c7,0x282b6c8ad8a7a38688,0x70553b6a0fbc9d8e1a,0xab6c4bde4ac41d1414,0xca250d7cb03efd48aa,0x29e8e0a282bdfa9415,0x702bada9bddddbb6f9,0x20ddedeabecad52357,0x6749ee466431bafb10,0xa9b5e76c1dbb1b1038,0x1ab30b2be981c8db60,0xdb62aaf58b4c26db43,0x7d1d14c2d72c0eafc6,0xbaa3b666db64ac6ac5,0x84ee1c3def698b6]) (by decide+kernel)
def stopd7_6:=stops 40 [0xcdd1878d1f27857cbd,0x465002187919047857,0xd97690a78bd0430f1a,0x4fb041b2142758508d,0xc117620284bb100828,0x17614390bb3671ecd9,0xa62ec106ca63ac6ed3,0x82187d824c2967596f,0x618e08bb0c7185d863,0x4262ec4024c7d8638f,0x765b9c1bb2f72262ec,0x1b2578dda4496e90e3,0xaf6131fc59464caf10,0x40c3f4110495e08a6c,0x21869396c3121fad8,0xb9c08d1f6d861a3e5b,0x10297609854bb9c68b,1]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 113 566 [0xa8d509dbdab93b6157,0x288be493e5f0f0619d,0x189246b12791b45f3a,0x575893b3b279d932f8,0xc76b6c4ab9fd75892e,0x1d89b952a8ed6d9759,0x25b6e59572406232cb,0x6deee7f22c68eba9fd,0xcb67f3ae91db91324b,0x5edffc3cfdae92b48a,0xb6ed3963b47ef0f7b9,0x2079069259ceaae4d5,0xee9e35d9d830f9b93b,0xbb035991c]) (by decide+kernel)
def stopd7_7:=stops 40 [0x5f25db0b8e2bc8147b,0x97451ea5f268bb40,0xdc017d96e08012e9ea,0x3e8ab445f64f97d902,0xb8a08029c504016e28,0x4f13e28240a7141205,0xf14194478a09e23c50,0x8e2bd00a095620504a,0x19005b97e8ee075b0c,0x7f219205bb601c0f52,0x3ec3a3fa221927d86c,0x89e3fa02192ec864f1,0x95f20754af11e821dc,0x543ac38c17a3bc1245,0xe9234eb103bd1de3bd,0xaa1ca9d63987caf1d,0x40ea95e]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 97 450 [0x3f75db9413b4708d02,0xd4cca08f4fa8c3fb8f,0xed4ccae423e3eeaf7d,0xbfdba4c3b49e65870d,0xc7c99423e0a6ad72e,0x687c23f19e54aaaebd,0xd7b1979455f424019f,0xab3b0e1f6c24125f89,0x184821d0fcb2fdbf7e,0x1e6f7ce997e5042422,0x683ad1deeec1042430,1]) (by decide+kernel)
def stopd7_8:=stops 40 [0xc70d497f9d691e38af,0x7a8025f147a9cb9a2e,0x7382002ae7382004be,0x67a2042ae678215720,0x60ee102ae57821573c,0x11c578eb020e758809,0xeb092275881d60ef62,0x42a45583ac40ab07f0,0x770cc854956d80583d,0x8caf902f6578809708,0x94513e2025c51fc398,0xbb17b34558817b2bd8,0x3012ed89c715e73268,0x3832ec0fd301345da0,0x3d401c607a8038c0fd,0xac0bb447181fa71810,0xa17b81816ec3117627,0x381031f870]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 80 579 [0x9fb0f5db97906104b9,0x5973e5ef9dbaceabe7,0xc9e097f5c28657c97d,0x6ce523ae55a747f287,0xfd069edfbb4ebdf3ef,0xb114bec9d893b5e2bf,0x2072e75a4eb2e79f89,0x173c189bff1]) (by decide+kernel)
def stopd7_9:=stops 40 [0xa0801c08969c0940fd,0x819343850b50070a1e,0x70224a002623c401c0,0x2826a0141c089a8088,0x596a0801c089280381,0x404bd0470210494e0d,0x1c0886a20470225a70,0x7021e434e0f297a881,0x20988eb0427a10eb04,0xc83c10433c16008738,0xda20e043b81042a533,0x181fa38e15a08e0a99,0x581f24367181fa41e7,0x38c0fd38c311f2704f,0xe3020d3d701c607ae0,0x4704f42252f8e303f4,0x8e04c494e00988f10,0x2c070225a7020ef9fa,0xc0702064d301c287a8]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 208 592 [0xfad213126627dda492,0x673bec9dae18b9ca9e,0xae9b9f12fb072739ca,0x7118dd94de6c49c66d,0xcf1eb6a4adcfce2ee7,0x52e4ccc6256476d48c,0xdaf3462363312b5de7,0xb2d7903177ca599898,0xc4ddfe75909892773e,0xe699730fbe06d65af9,0xebeff3cf2e53fc65ae,0xd0951b1e994588ffef,0x84ff7ea88c3f33299c,0xeb07acecef3e4edfba,0x3b1703dad95db5e258,0x77c89e61eb2703fb43,0x69125cbb9c9d464b67,0xfd88585eed24bcb119,0xc5ce54f7f9ad27b625,0xee703fbb33bb16a4a,0xef316b6b02dce5f6]) (by decide+kernel)
def stopd7_10:=stops 40 [0x39c089ae0241381125,0x224b80e041df4d700c,0xb411c0841a9282c070,0xf0470221a41e08e044,0x38a5e823810a950d20,0x8e04435f0238112d38,0xe043b011c09290d7c0,0x9c1440f5007051ea20,0x1f208e103d4100387a,0x28f5382b11f2704f45,0xdc45c9c1441a7ae038,0x1c188b504704f4f913,0x387a823988f9c188b,0x549c2b411c20d3d416,0xcc85e1c345ca0385c8,0xc0484fd21b602427e9,0x41214b4714484bd7c,0x84bd7c082090a1af81,0x9d8082090ca434a9c4,0x202090]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 130 657 [0xb6a14c146236d4b9f9,0xd4a5b9a3052c11b114,0xcd796762a311b13df9,0xe14d12fc7460a640a5,0x704762429b35e535bb,0x5b5a2b77f97b9eb0a,0xf94ee3d614e84f3f7d,0x46c14f07f9dc7dfd7d,0x4d5829b31853239a0c,0x8fdb0a74979ad0a708,0x29f0ecef9041dbebb6,0x310a803bc76c29f36c,0x90a840a88e42a1029f,0x9d3b3b0790410a84d4,0x683ca77bf8f585467d,0xd685481ff29dd60fad,0x1085464bcd9]) (by decide+kernel)
def stopd7_11:=stops 40 [0x837c54ce71042210ee,0x980a99dec120a99de0,0x20a99dc0980a999e0,0xc704894e2024421dc2,0x7604265b8488cbb03d,0x7041084ce744122c0f,0x8810488449c244404b,0x10879074408244220e,0x4265b8809108730209,0x85484894e0884cb714,0x816e12268b34012259,0x48439c3f42063d83f5,0xcf70fd451087b87eb1,0xee083f421ce1fa118a,0xd1300df3dc65d806f9,0x2041037d271010df2d,0x50df2dd102081be83a,0x1be7302081be79071e,0xc00448778808570808,0x89081ce0022439]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 116 677 [0x7cc0c4f9e5cf9afc12,0x7f2c4f4262e6cfcade,0x5f3dfd65cfaca5d7ac,0x488d8d9587e514d77f,0x3ad2c4be83b65e6468,0xe7e75c5dcfae24e7d0,0x2fad13dc91b57b2b12,0xfd7afbe4b4b9236b8f,0x6bbff97b2bbfacb5ef,0x5cc8d0b88d1ad42f65,0xea47ff4715cd9d69fe,0x1ff7795ae3ff9c6]) (by decide+kernel)
def stopd7_12:=stops 40 [0x3b9f044877a20890ef,0x978e7085a81de10b06,0x10b24e002160c93000,0xca9de00216a0938050,0xb1de10b0739de8820,0x70027e5b89f8fe1ea1,0x303dc0069d03dc4fc7,0x604c0cfecc081efd80,0x40c7f76285f8e6057f,0x10efec0800443fb0,0x4dbb142dfb00287b8e,0xdfb00881127ec00206,0x9c00411d3dc01b4843,0xfb02001107ec080044,0x38e0010e7ec3800449,0xf60410820fd8104209,0xf1c1081cfd87042093,0x6bf61010ee041124cc,0x3b0200]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 153 698 [0xcfd91b195638eaa3aa,0x7d9b19d467415e9c9b,0x19d7215f1c857c0578,0x35a373f8d6859fc675,0x719f857e46b46c2bf2,0xc202c102c002bf19f7,0x4f30b080b00842c302,0xd7c85860582432e386,0x2c50dfb17242c40dfb,0x2c435c9342c502c60,0x27e1640163928fc2c6,0xb307f682cb02ca02c9,0xa0b3c0b380b340b240,0xb440b407a5dfda35f5,0x50342d302c9350b480,0x1bd4de42ca350b540b,0x696f5e67fc85a60596,0xc002d602c002d0357f,0x8205a26a6e3e42d402,0x27216901661a85ac05,0x2350b5cc67f85aa058,0x2c335e42c202d802c,0x1efeb3fc2c339d42d8,0x1f758ee82d802d62]) (by decide+kernel)
def stopd7_13:=stops 40 [0x1c57f6404df60440d7,0x1e32e1121dec5a3b88,0x432e10ef0432e1182,0x21b0890ef0432e10cf,0x40460770221b08c10f,0x30484127001182449c,0xc7f30285f8415d2fc2,0xcf7040023043c2300,0x50f70010574f700103,0x2300c9b30285b8060,0x46093808811824e0,0xab605b820011820e08,0x1181041c1046041271,0x823043d10208c10f04,0x930207b9200c0f77c0,0xa90db0646fa4ab02bc,0xba3f8aeb02fc03a607,0x8df040181bec0317e2,0x60c]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 113 729 [0x4eb2265795c9945af9,0xc0dacd963feff3ac0c,0x31bb3ce85a5be947fc,0xa7d6897aa67e063361,0xa9158d37ec5e7cfdbd,0xcd92d5ce3031a53f25,0xf7de896ae67e50c54f,0xe84c6c3746cbee7e53,0x9358d433bee23a9786,0x4569f93146f253f266,0x16c606e53e8ed06476,0x6456375f286ce64364,0x16a9373f666c124741,0xfb37cf7]) (by decide+kernel)
def stopd7_14:=stops 40 [0x6e0057581ee0030cb7,0x181ee018063dc00ae9,0x100606b806140f7011,0xd704c081ae0183235c,0x808797cc5e3fb020c8,0x8f0a960578ebb02bd,0xc00bb95e818136152c,0xdcaf17720538017729,0xbe1772bc5dcf15e885,0x2e24d048cee1779457,0x624d00044989340011,0xdc4a4043b893408412,0x857b40818ee242021,0x4000877b40940ef0bd,0x17a10e7680020649a,0x25049da005011270,0xe4042073c80010e768,0x8a4043b]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 125 302 [0xd9c7b1b0b942467e77,0xf669b0b9091629ff26,0x9575c905ca3d361731,0xb9c84d965c7ce3e4d,0xa884dfb842e90d0ba0,0x85d62309d3bf66830b,0x5da05d82d447e58d3d,0x2227f85e005de05dc0,0x5e205de427f85e405e,0x963417901780175908,0x3d85e61bf658d15346,0xb2c7e17981738ce58d,0xbd42a6bec1c2f4359,0xd0be00bdc0bd80bb8,0xe802fa02f902ec02f6,0x2ee02f902f702fb02,0xfd02f802fa02e902fc,0x7c8085fc4b0bbc3fc2,0x58d05e21ff29a17f81,0xd6]) (by decide+kernel)
def stopd7_15:=stops 40 [0x7a23030877a29010cf,0x8cf6820610ee303085,0x40433df480877c8087,0xa07d843b925c215efa,0xef112021dd2024a33d,0xeb1559010eb14d9010,0xf7240048cf790106fc,0x197e3848caf2424640,0x48cbf1234857b1889,0x57891902dc009196e0,0x4d890008293604246,0x818fe2450bf241051,0x4d89142dc900287b92,0xdc9008811272400206,0x9c00409d3dc00b1843,0xc90e00112724080044,0x90e084127240821049,0xc36c434bf0db0952fc,0x6da42b]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 138 768 [0xd1b096b42f60e0eb2,0xf083c20ef60f2cbd74,0x231732d626294ccce0,0xc20667944dac1d6a6,0x4c6ad8d593092248ca,0x922f648a26ad0bd818,0xea5af3ced9126897d,0xc6fd8bad930c5b1bf7,0xc4683677d93c6a250e,0xa6bfb1399cd2e66349,0xa9bc951b57b62632de,0x32debc9729ac267323,0x92c42c66d525914d67,0x3a1d7ad15bcdaa2b22]) (by decide+kernel)
def stopd7_16:=stops 40 [0xdb1440f70db0028f7,0x2dc36c016e1b600bf,0x86d97ec661b65f86d9,0xe1b608af0db1c57b1a,0xe0825421de12a1121d,0x27101051dc21a1121d,0xf082921049c0041491,0x41418fe1450bf0918b,0xee002463dc004e87b8,0x1419361450b70028a1,0x82927011020a49c004,0xa20938d58a2dc1000,0x41487a20410521e082,0x7450b500e8a1eaf810,0x111d0449403a081934,0xe82504d40287411350,0x1d043b810074112500,0x852f1de2020789dc2,0x20850ef]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 146 789 [0xdac907eb2739ced64e,0xc7f0311b1abd64898c,0xf3036b963fd606227a,0x6cda6037184ce8651f,0xbc31a6fd8b66345c9a,0x6bcc9896f5e489d36f,0x99bec8c6637ae18d27,0x18958d45645677d94b,0xda6d4cc6f246daefb2,0xcaea3831fc7f8359a4,0x91e1f2749c75ce0654,0xe44d0e0cf7e4b91341,0xb9ca3f059c8c54c812,0xcd958eb2a3b6a56a34,0x2eb64f9d95af9fcadc,99]) (by decide+kernel)
def stopd7_17:=stops 40 [0xca17e5030cbf2978bf,0x5fe8285f9411d2fc26,0xc206bc7794645f8228,0x8ee081af1fc082063b,0xe87f040c17e77040d7,0x304e9fd082063f8206,0x20818fe701031fc10,0x1dc103323f81040c77,0xb795e27210af081ab,0x217e2563f895842fc2,0xe11717e200043f821c,0xb840200112e100021d,0x96820012e25c200043,0x5a004002256d810008,0xaf041171de08004349,0x61085780c810fe08b8,0x852f24e01264b71]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 234 827 [0x285034d5446e4aa94d,0x3aa29fe8a4ba36ff8a,0xa6881f3bc681859baa,0x9bf68a7c1f3e321798,0x4f3dd7cf2e5ff9af71,0x5a757546bbcd4f90f4,0x371a4eaf2a26a9828f,0x5339c6dfe491897316,0xcdfba7ce4b9c683249,0xa22906a63599cef327,0x8b12144dd11f52cd7d,0xa6a7c899728d45e277,0xe90aa07a70bd933e37,0x2454fd9d2f49153f9b,0x376a7ed75b247fa79f,0x894fc99bf2667e6daa,0xd6dd0fcff8a68b9b2e,0x50ff971fe529bb4a6a,0xfd0fcff43aaccce56f,0x733f31f9fe4b5c96d6,0x54d5758c7e572d43e6,0x6a8aa310b77ca8c42c,0x4e59a134b46216672a,0x2e40c26335193e56c5,0xa3794f98b2db138a3a,0xce4c7553457da2e91b,0x3558e8aa367f49b2a2,0x57352]) (by decide+kernel)
def stopd7_18:=stops 40 [0xb00d010f709b0010f7,0xa1ef1021439c2140c7,0x42893842940f75010,0x5030cf70852f1ce080,0x50474f709b0850f708,0xc1042873e80850f708,0xee00a0619ee00a5e3d,0xee00a08e9ee13600a1,0x2818b701a0b701a0a1,0x2940b75050b78850b7,0x2dc014647b820050f7,0xb940c32dde142dca5e,0xa16e50474b709b285,0x3724c51916e08a16fa,0x21ee00206bc9382001,0x40c7b807010f78400,0x40d7936040020649d4,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 386 736 [0x28de436f39cd283ab5,0xb80f18b42352dd1b23,0x6dc7d9a1b89c83ce1,0x20bd88ba0dc02306dc,0xe6725ac44d63973437,0xdd06e83f144454b86,0x3a21e9ef311d06ea73,0x371036f24dccb84e9f,0x6ec06e43c52c9f21a8,0x259a0de097e4377318,0xfc86e813b10b58c36e,0x41f441d437442511a7,0xa721bd01bc92e6912b,0x6e04b951251075c86e,0x86f6112b42544154b8,0xe9ce30dc84f86f8720,0xb10b10341be01bd01b,0xf0dcd99b9c6686fc12,0xf39f46c37f357ca837,0xe082f6361c081c01ce,0x87061b9b77e8383350,0xe14736838401f3bc6,0x4070e35d46e5da0e18,0xa7d9a8cbb40cef8861,0x5ca0712061a0710064,0xf546f21858d6d070e0,0x380225a7af43b4dd53,0x25038a1faa6ae83850,0xda3b44b46f20c32c03,0xe0df5a0c340e2c8768,0x6fa9f5a3438d038c25,0x21968d55070c07021b,0xe720f9f1bc1c706def,0xf63d43900de514f871,0x339c61c901c89c839a,0xe2889683950394039,0x4e839625e0e1da0c94,0x1cb8f9543b417293f8,0x5c35341cb01ca81cc0,0x20730072e39f508d06,0x35141cd109d0734073,0xcd819792e68654061c,0x6b90e780e74061ce01,0x38b21da0e540e6489,0xe800e7c9783896830d,0xfa896a11a0e640e840,0x83a303a2039903951d,0x846838725da0cc069e,0xe680e58736a13a0e68,0x503a425de0e8c0e880,0xe980cac0c3c69a83a,0xd51c87520750030e9c,0x243b41cb01d601d581,0x5e721d701d6909d066,0x762075a073a076007,0xe31876807667208764,0xe076c076a27c3ae039,0x20d5ffa692b19a0876,0x3b839c2f50d0b980e,0x4f739b0e24d4de43b9,0x8b7887701a1dd1cd2d,0xa92c17b8f3d3454172,0x3d0ee80ee40eece659,0xde89ac1de0f42b4d0d,0xef353e1]) (by decide+kernel)
def stopd7_19:=stops 40 [0x2060bf4980040d7926,0x40c9b00081ba26c00,0x19360010304ea6d080,0x63d820608939803808,0xc93020010326ca020,0xc93000819926c08004,0x1ce2720021ce00206a,0x1ce0020b79ce002b42,0x87bc00010c780002,0x4a07b8f380087b9b68,0x71a4e0140568449d40,0x49c10050112700a021,0xf70025740f700a0256,0x81ee004acb70025610,0x824e0021c21ee018de,0x870800941272530012,0x8004a093870800873,0x4400087b00095a824e,0xe7001171eed80043d,0x21ce2010008938e040,0x1000]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 249 958 [0xb6714aed54556e538d,0x371974696734446d51,0xdcfaa18b5931414e76,0xc0f9f52d64c45dd139,0xb8a198d86d36307739,0x6b3798adaa8ab6a8d7,0x8c51f14f499f8ae346,0x3e7d5ce349e228e95e,0x6b39c7ed70d6214695,0xa432b7d93ff57cae31,0x989ce2b68fea436925,0xf71a7cd27b54f91a8e,0x5494f79348d6a2378c,0x9efbb1d612b971a9f7,0x76c9f2049c6ac9fa9e,0xab6bc9eb1b202b505c,0x23f6237893dc9f348e,0x37923f64167a9f2e4d,0xa98ea36863f6137246,0x94fd9e1d5c90953fc3,0xe33f5318b587d5655c,0xddf6e79e16d493ba7b,0x1aeace9ea7f934b758,0x5b1724b519d6e364f9,0x7f9e73776bf3edcf8a,0x292dcac0faa7e5a5b3,0x6b7a4528afbca515af,0x587e7fd734e06b6a2e,0x97672d38a914ae64]) (by decide+kernel)
def stopd7_20:=stops 40 [0xc20004398402001126,0xd81000892820012e24,0x80043491a004002246,0x45c73820011724e0,0xe0070421ee032043d8,0xe086ac21ce0058421c,0x81ce202103d810d596,0x42093080840e71c08,0x4217126101081cc201,0x206923400821048c10,0x2080a1f902103d8104,0xa9de19210404ef4408,0x33c1041013bc20808c,0x4a5e8809e2f4104101,0x80b227c108093e2025,0x40813bd10208102878,0x8ca9de6e21025f8648,0x1e4341040813bc2040,0x80877a21010fe44082,0x44201044b910]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 188 1031 [0xf2cb387e4e3fca5479,0x3a896a65287e7fb414,0x5c7d1b349a527344e2,0x2d452c6accac43f702,0x9675ba2e719fe491d2,0x75935c6276676bd6d7,0x68a5e372d2cf77f9ba,0x9911a5e334b43079d6,0x44643719a59ea7dcda,0x1589ca1d172061366f,0x8527cde718acee9e5b,0xdb05ad0a29abee774d,0x8ebcad2d514d639a9b,0x526b727794fb7b11d4,0xba8a58729b97694ad8,0xa3ffa2a333b994fda4,0xa99502a452994e95b3,0x8246872f3f7334a7fc,0xb674da573f3ebefeb2,0xaffcb6746ebe7eb2e7,0xc2656e87c30f44dc30,0x23c9b855b3ae121fc0,0x1dac0dd4d]) (by decide+kernel)
def stopd7_21:=stops 40 [0x688104b897221010ee,0x881043495a24008225,0x84020887221008221e,0x20885a20412e21c8,0x650877a20410d21689,0x43ca10cf1650857a21,0x414e10f216087949f0,0xb908790b0414e10eb0,0x43c77020b90875820,0x80410f21c3811e33c4,0x410f21a0821eb8870,0x878d216801043c85b6,0x41043cee0493657820,0x2bc405a843b98e47f0,0x365d88081aa770421d,0x8dccaf1010a10ee087,0x1013c1dc1262021dc0,0x71487cef1010304ee,0x820e299e0820e29de1,0x10e293e0]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 150 627 [0x51f4a442b502a90ff2,0x9fef7c18003f5bcc42,0xd1e51d62151ac42935,0x9cb735af9787e2159a,0x6113bac1e5b4ad6215,0xebe4d285ec42c19c42,0xcc1efeb5a4c42d21ef,0x10b43ff5d397885c43,0xae178ff8651f885c73,0xbaa8442f3984ff1ff3,0x5885e36b5af987bfad,0x18868860726f30d3e7,0xd42218021982190ce2,0x4ab10d0056886072fa,0x886a7328fc1861d75a,0xd7d684370435043616,0xc43904383e5a3f079a,0x887473d3ef6d526c3a,0x794dc9953eb75e3ef]) (by decide+kernel)
def stopd7_22:=stops 40 [0xc204f90f9de38ac89f,0xc1040e73bc10409f3b,0xdef84043f81040e733,0x3b9f0804112e7c2021,0x895be0412e25cf8404,0x873e0410d256f90020,0x5be0412e21cf840208,0xbe0410d216f9002088,0x9f0454e10cf49d0857,0x219e083d421de08a9c,0x528cf101251dc083d4,0x2ae21c2010494870e0,0x8d2168010494858209,0x708087f08b45f02092,0x15a2bc71a2ad00e2ae,0xeb402021d6d84043bc,0xefb43788b457880868,0x43b8402b4774e1010,0xd84]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 191 1083 [0xe9f2849ee334d07265,0xe49f75ddce8ef7c1fb,0xe9a5ac7adca61f94a6,0x35b06a363778543f67,0x96eb3363d63f1fcb0f,0xba94beee61fcab7591,0xd97eec6e1a80d2b9b8,0x528bf7d3f083bd9339,0x713bf51d07ef9bad3e,0x5be55423fe666d649f,0x344694bef28fc8dae1,0x50196adcbc6509b5f2,0x72ec8d28933bafefc6,0xc993a449b3c3b59f9e,0x33cbb727fdf948ca5c,0x99e19410333f386513,0xa55a19609a82e91bee,0xafa52e648b2d5f7378,0x446216e6b585a658f5,0x946995ce459f9ccb72,0x3ff18fe19d63e6b]) (by decide+kernel)
def stopd7_23:=stops 40 [0x4804043ba70804112e,0x475080868ee402021d,0x5a3b85f44043b84043,0x1dc22d15c12d15c202,0x10ee1010c14ee9c202,0xcee1d31010ee1073a,0x10ee1010e7cee10107,0x68eb101127cee3a110,0x868eb046ea57b608,0xec86ee5f20046ea75a,0x3bc9340c7f1268a8e,0x1936252001bed070,0x1633dc9000bd3dc934,0x70049da0009d3dda00,0x48007bb41c00e724d0,0x7242001ee4a40035c9,0xeed071039c9341c412,0x207b929040d7252081,0x908]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 239 1032 [0xf725f115c11588491,0xa1160114ca4bece229,0xc10a411581084948ab,0x445044116885e6b10a,0xc11150fb83097c44b0,0xae08441157422a94fd,0x907f288844a2151088,0x5f4a22d9cc45a19c45,0xb1d2cb4b3522b65323,0xf08b8081a42aa52c14,0x22f1cc45d1154abee6,0xcd68846081c1555f4a,0x8c208c008be222219,0x1e153468d1a55288c4,0x868086208c6084808,0x880870086c08ca08c8,0xe0a9d2bf47fb215088,0x234023382330231822,0x8d408d203088201514,0xf175f0ff188d808d60,0x9416704ff865e67fb3,0x6b443919c46d046421,0x329f2d1f822371cfee,0xe23792bd0ca21b8ce2,0x3a047f0cbcc47019c7,0x79ad2ff32ebe44160a,0xa8c28c25ffb88b052b,0xdd711c4cf88e20bbd8,0x88e808e61a23906b3b,0x23a86e7d1ea11cccf,0x3959f11dccfa3b423b,0xc823a098d08f008ea2,0xa37423d823d023b023,0x8223e0b4d88f643d4d,0x59531ad4da35423c06,0x8da31529b9619b466a,0xdf6]) (by decide+kernel)
def stopd7_24:=stops 40 [0x8ef2520719f2049c9f,0x715e38ddcaf179683,0x855641b64853641bf2,0xe404a93e4a40df9b64,0xa2bed0a2bda086aa3b,0x680151ced002a3bd55,0x2fdf345477b45440e7,0x80231ef2000a37da46,0xc80028d70017a28f76,0x5e40a206b80143de6b,0x1df2003a3d45101ef3,0xf9018bf68f0af68f03,0xc8007e91e8fed021cb,0x3165f8aac8007d8a6,0xe76801e0649c62c7f9,0x862de134007bb400f0,0x200063dda280c7b85e,1]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 144 1144 [0x864f36728fca50c3e1,0x252abbbae3e4caefa5,0x8c26e42c3e50615b0c,0xcaa922a46967c606e6,0xb5eb224b729af36465,0x96534dfc668bb39bbe,0x4de334de53426031bc,0x9fd69353d97f1549d0,0x77baf49bf6cf636a3f,0x3485a64f1659d279d6,0x36bf2a3b9f6f9ba606,0x4dd111b3bfaacaab96,0xcc6c60ee743d90a23a,0x1988b5993acc68a58c,0xfbde54c0657b27598d,0xccf7b564ab30a3646c,0x340]) (by decide+kernel)
def stopd7_25:=stops 40 [0x3dc2f6816e00624b7,0x3dda000873dda0f38,0xa07b91e802dc8f405,0x9b2001ea224003de40,0xdf9e62ab2001e62,0xc00c596f2000c59ef2,0xe4101bf3cc5564103c,0x20df901024fb41752b,0x37e6da2155906da211,0x2040c9f683e257a290,0x405495ec7a3fb1d8ff,0x683d657b41eb09f3be,0x5ef855641b72027c9f,0xd105fc80fb27da1839,0xec40df9762aa20bb14,0xa2ab202a4eb14d1bf2,0x2ac718595600c2451e,0x720952ec772]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 142 351 [0x62742f9048a0dcf9b2,0x85f41220e23a82458f,0xc891a167c48c02fb0e,0x85f80391bbb89a2459,0x4370eee269a74779cf,0x7f023d809091c1b0bf,0xee4f11f003091c221,0x213cdb20f2c490048f,0x900d123c3a09de9892,0x81f3edf374c49101c4,0x9d46282ff08d9d352,0x9b0c00461ef62160ce,0x4e187b39d04ef4c58f,0x230ce24906eb4998d5,0x341d9ceca8e0e0ef62,0x412ce24706c3012107,0xc21819ceeca2b3860,0xdbb64cd891e1d055ca,0x1b51]) (by decide+kernel)
def stopd7_26:=stops 40 [0x3af90a207980e428f3,0x7139157c831760b90a,0x4718089c8e301c831e,0x409760b91038c100e,0xec32791568817232f9,0x413e5d82e478cb63f1,0xbb1c7e455be05c8cbe,0x5c8eb05ca5197c83ec,0xd81723ac1724875880,0xdc66411560b90b39d6,0xbc904c903dc904c803,0xc5f84c80747a84c8e2,0x1cb1fc26472cbf0990,0xee0112cb70990018f7,0x7b801cb2dc26400e59,0x8fe1323ae5784c80a0,0x169215e13215257b20]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 135 358 [0xdefb4eed7ba3b7696d,0xa0889266d2da75df7e,0xcdbb449625da24a824,0x9212daf7b449811125,0xa24d929dda7449a049,0xfe89384b2c1f683ed3,0x4224b80b6928926232,0x3127897b39a5424e8f,0x50da0b6889093e7d29,0x25da25012f67126412,0x92c092a6d8449f049d,0x270126c12681260978,0x912881284128812841,0x7f3a0c7fc6f55eb1fc,0x5b83728e9b34dfb14,0x1a25200b7825186dff,0x906ce9b34e9dcd82e2,0x52888570339a25200b,0x251298e62]) (by decide+kernel)
def stopd7_27:=stops 40 [0x5897a43075884860ee,0x39c0243077868a4307,0x860ef4840c1ce01218,0x9cb18a077de3057be4,0x93805058c24e02f183,0x83b8654c15e00b18a0,0xb007b90f982bc40cb1,0xa3077120db207b920d,0xc906307f1212d2fc70,0x6c4800969ee380183b,0xe480443093920018c2,0xe00c04e9ee0058cc1e,0x487003093920400c24,0xc9022061271c00c1ce,0x78e2060e7243881849,0x5e21a2465f8bc8e307,0x83b84352183bcc34c1,0xe3182fc4b4517e2051,0x968a3d]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 134 696 [0xd671298444a5118491,0x40411c62539486b62,0x9c440318840238c4a8,0xa412a40b9ca5ec35a1,0x2e904aa110ba044d0f,0xc44619e10ba810b044,0x566b3518431f031d01,0xaf0c912b0343173e89,0x8636095a4a25602559,0x343193eea257825706,0xa9a258818d1f7512c0,0xfec12c412b80c6c87,0xe90f50c78870f512c8,0x2840b6412bc87aa218,0xa025882598b5112c01,0x5868863e430c808625,0xef98966730c9444a22,0x5fb3610bac4447d19d,0x6d2f0bfd2430603060,0x1aa8b425a81838]) (by decide+kernel)
def stopd7_28:=stops 40 [0xe0220a3093808c60f7,0x803a3092be0428c21,0xf0d78c1de1c609d1de,0x347f0ad3057820c60e,0xef0e13057843982fca,0x96880060ef0e30400,0x77a00400c256d81003,0x812d2dd7182bc12e30,0x8400c1ee0035e3093a,0xe080063093a80c60f7,0xe3ce00c1ee002b4c1c,0x3dc014696e00a3681e,0xe1c200c5049c004398,0x820062824e1c200c1c,0x201003093871820073,0xdb020061251000c1ce,0x100346123400801848,0x805c60e7040171849c,0x4103073871822073]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 214 775 [0x6e327425b025a9f752,0x3d93a12dc351fba909,0x10c4b80e8225c10d5f,0x897223f53e6d034240,0x3474d47eb39a25d03f,0xa69cb0756cf4abe7cf,0x7689724a25d03f12ec,0x89767d12f0a72fd967,0x7a7da69f351a625e06,0x153cd03b2548897209,0xf58cda0684820e83b2,0x97c43dff128c87ab1,0xe1efab78cb8980097e,0x826088cbfa9f63a84b,0xf268986098431b425f,0x243eea2620c4523f69,0x8a08b0f474d444c503,0x9f30cd12a861aa1ea1,0x54098e03b0b426310e,0xc4b811612a19b3cd09,0xc911124ce4d1320872,0x5113085f63fc160e84,0x665e260826582650b,0xcc2bca60e84c911125,0x4a24a8883cb1334784,0xcc0ea20c3af2a9899c,0xe01c4cd0d962641f44,0x4133cfb4d3e6a34c4c,0x44c3182a4679a07130,0x46eca7fc3459967]) (by decide+kernel)
def stopd7_29:=stops 40 [0x440d1848d002206123,0xa20478c21a74678bd0,0x3d10718233d1083077,0xd12004610b44201184,0xd90c324af4408d1842,0x610b2e53c5d8b2982b,0x9cc1d65ca3d820a73c,0x78cf0417278c216082,0x842db023c610d0e304,0x2bc11e34610b4008f1,0xd9147f4a33057824a1,0xf0e30416a77a52982b,0x15e43a60af0443a60e,0x7784f90f983bd29c1,0x184adf0830778209f3,0x610b7c1c608cf7c801,0x842c38c14a33df2004,0x8eb401c608ef400a51,0x8ef0e30468eb401c60,0x9521c60]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 110 1174 [0x7f15c30cb0c04c0a5,0x1303a489720ead144,0x21f0a2cf0f44ea20ab,0x9a209a21d444d004d0,0x61ab84d461f0ad2708,0xe18602614ca1879438,0xd37b566b3bd1348a74,0xcaa74fd13481348449,0x1abe79a043906a64ff,0x55cb134c01fc344d33,0x69c20e74a5a7283ad4,0x6ce893272a24ce92d8,0x13a]) (by decide+kernel)
def stopd7_30:=stops 40 [0xc13239d69521c608eb,0x4020c1d6d84183bc38,0x3ae7083077883460eb,0xc1d6812183ac109798,0x4c9257b63460eb4868,0x673460eb0474a60eb0,0xe0992caf4033208eb1,0x3f811d3983ac132695,0xc40f61000b1ec20016,0x884163fa7082c7f082,0xf0024a58f57c20b1fc,0x39c02a2c73805458e,0x5458ef44a8b1dea8b1,0xb964818fe08b2c5fbe,0xe00b240c9b0008b2c7,0xa25d8812f2ec409297,0x7080090f710a8af101,0x400487f08545]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 163 1225 [0x1a65459c0720993951,0x1479d2ceb51596a49,0xcf732444d4093fc09e,0xdb232abb7eb232c2b2,0x89367444cc0e82b79f,0xa21f26759cec2aac0e,0x28fe9361fa6a24d9e9,0x135c1358c67ff226a9,0xf31358a4ff94ff1360,0x364a5dfca26e3f367f,0xcd26e6e55a26d1ce31,0x74dde26a8689aa4235,0xc4d820fae610a1364c,0x36ca6ef1360344db3e,0x69671370e60ea13681,0x7e8154d32830d3ce58,0x374044dc04dd059799,0x5184aa9cfa91e73fa1,0x384138037137c1378e,0x271148b297d9d1e11,0x6e26f]) (by decide+kernel)
def stopd7_31:=stops 40 [0x3f8424207b080090f6,0x487e89286897738424,0xa25d80125487a80125,0xd21e6004bd21f625e1,0x521f625e9081e6004b,0x81e60034521e60034,0x5490e700a921de1a29,0xe480243dd524207380,0x85f807490f5249081e,0x2dd2062fc22c7f08b4,0x165b8008b487b80135,0x24a07b804818f7001,0xb1fc9043cbe64f1fc,0x216207b00c858f6019,0xe71c00b1ce380163bf,0xc7b960c3427f0e2c40,0xfc0160c3429b0045d2,0x12acb74ab1]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 195 1251 [0x9a543726e8923a18b9,0x9f2b3d17720f25f031,0x6e880c4fa3726f8898,0x2a40611993d6838d1d,0x2cd0c0f26e4093f937,0xdc99e860792039467f,0xa6f3726e54e9a5e4dc,0x9075d34bc9b9bec145,0xdca198d862c41e7907,0x40539cb30354cfb7c8,0xb7e3da35a03906fec1,0xafb67bd8e7c56fe9cf,0x5fa45becf102d8e634,0x626e4cca603547359b,0x7bccc0e400d533edfc,0xa5137c0d535ea029c9,0xb9c79f6f9be44d1ed1,0xd2b5fa1333dec73e6c,0x59f9039487771029c8,0x9c65ce32e515a89634,0x3226923cb7c4d8cd87,0x319b6f9ba5be260]) (by decide+kernel)
def stopd7_32:=stops 40 [0x9001459360044340f7,0x922c18fe2428b104d8,0x72400b064d8900bc7b,0x70058274f7002c658f,0x2438b1049c90e00592,0x10d5458ef0955458ef,0x428b1049c02a145927,0xc7b8a2c18fe8c58bf5,0x18b1ee00b743dc00ab,0x1d5e3d400a2c193601,0x43a2c9a80745832680,0x160c7780745a826a01,0xf0b063f828cb063b9e,0x7f160dd0fe785831dc,0x63f8b0609d3fa1160c,0xcc8fe045831fce0b0,0x8e72cb8bf0872c5f96,0x2c7b9b7802c7b80785,0x3cbc73800d7]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 92 1266 [0x69bc89ea11b8e136df,0xb9b7ffc89ec72427b0,0xb379356c668bd26cd9,0x689f009ee73c89ee1,0x90e828f7793a66c27c,0x21ca7913e8e44fa04f,0xaffab1810e1b8dafa0,0xdf340af04fb00873d8,0x9eb09fa026bd13f0c6,0x9e96ff19a8e3a6ef4f,0x539c810e729fe4f59,0x12ebf427f1c9bcc6d4]) (by decide+kernel)
def stopd7_33:=stops 40 [0x1af78f736f0178f7,0x649c032896e0035cb7,0x2c7bc20058f700f0b0,0x58324ca0b063dc038,0x649803c2c19360a30,0x64d80160dd13600f0b,0xb002c18275368400b0,0x36505831ec01c160c9,0x700583324d81002c19,0x7ba82d40f71e70058f,0x5b801b3a07b80653a0,0x58f50010e58f700366,0xe0963dc0165c7bb600,0x40963bd10ba963bc00,0x13e58ef2c7365d8ba8,0xfe3e400848a39e23d6,0x8a3d400a3fe3c400a3,0xe7a801470cf3d400a3,0x33cbb109d85d020028,0x1090cf3cc424]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 109 1278 [0x919068ded346f246f9,0x8f96f8389b029c3bc9,0x36693bcde301ea6cf5,0x83407e9b350181bcef,0xf2d01ea1a49f5010e4,0x9be4ef2b3010e1499d,0x9bdca03f4205de6979,0x6979269eb3c0c46433,0x2a6ef4fb0b11a07e9a,0x205d9cc3c79e512351,0xe7977f382db7537d9e,0x366c0c8f2264fcb656,0x1d75dbdb3b377b]) (by decide+kernel)
def stopd7_34:=stops 40 [0xe3cc257f17638424ab,0xd9f8ba15f881e60057,0x760033ff1e619ff8bb,0xefc55a57fe2ed2b7f1,0xe3cc006fc7986fc5d8,0x3f8bb05f881e60807,0x76193f8bb440bf1b61,0x6fc5d87dfe2ec27ff1,0x7007525b820022e77b,0x70022f40f7011045ce,0xf0422e40e7040045ce,0x3c45c39cbf440845cc,0x6240160a459f021173,0xf2fd6462fc92c14411,0xa0cf3dc02c8c7b8a0c,0x8c28df00b055045c00,0xe03616e01646148bac,0x1b0816]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 57 413 [0x97d7ffb51fbf76ed3b,0xd465e8a208a161b3a0,0x86149574285877b4ef,0xd0a1a63e79378cdf22,0x529b9db5495748a255,0xdd7ecf5a17fa49b957,0x35d450e0d8a1c7]) (by decide+kernel)
def stopd7_35:=stops 40 [0xb0e7d9289fd8789f,0xe3961e33c72c20738e,0x61dc5d238af1cb2519,0x6c206b9201b0d71039,0x8fd84464fec12727c9,0x632a93e963b09f1db0,0x9fd8cae4fa59ec27f,0x107d8409701b09701b,0xcf243961041c90e00b,0xf61cb088ccf1cb049c,0x7b2f966c207b0059b0,0xb601b0b637dd85f6c3,0xea4bf00e833cf5d840,0x9fd0bf3ab0cf2fc33c,0x7e2002c3f8106797e1,0xf3dc00679d49eeb171,0x7565b803ab0c]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 86 1295 [0xaf0cb0f52e4beeb083,0x4c2e940d0ab265134b,0x2559206132dfd2e386,0x584cdb686274277083,0x83c97b743f70c987f7,0xa6907f40c4613199d0,0x637f7f49214de4de3,0x26f8c0479f56c935be,0x4fdfff]) (by decide+kernel)
def stopd7_36:=stops 40 [0xeea033cb70019fd0f7,0xf750b031ee0800679,0xf70010eb0f700cb2b,0x587a8800b0f60e100b,0x18796e0162e3ddb00,0x2f8c3c816e216103d8,0x3fb2e8f6cb63d8b2ac,0x84612f8125a95ecbe,0x98c7b6611ee708587f,0xf724a881ee4802a3dd,0xaf39c70014738e0028,0x2881ce385103dc00a0,0x81c28ee14402bce71c,0xca3803a394700747a8,0x4ef1039d1de01d0579,0x7018df1db8ae10383c,0xe0c5f92704f92]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 100 1294 [0xf0a361b37937ea6f52,0xb0f587afdd451c3eea,0xe319dc51d051b0d97e,0x19adfaf99b6c510051,0xdca6c4c68a387d5bd7,0x8f028f928a3a6b05ec,0xaa3cf28f288a0ebe62,0xca3cea88a406af8d73,0x4841480d688a423df5,0xa4c31488e452236ed1,0x73e6f2292108a460b8,0x72d8ac4ed49159fd6f,0x7de2]) (by decide+kernel)
def stopd7_37:=stops 40 [0xaf1fc182bcaf1c18af,0x82fcfe2414618fe241,0x9380c6f127818fe241,0xab2fc7062b87062f8,0xef103801de1563f8e,0xdc18f61c156578e009,0xc3806e3d8700dc7392,0xc8b9200f0f71c0371c,0x18b72401c1ae480380,0xe0018e71c0031ee2c6,0x8006bc9b000c15e738,0x82fd362414600326c4,0x322c4803c0c9b12001,0xc7b120c1127b1200e0,0xe401ee380063987000,0x3804439c01bc96e484,0x9ce5b200b7250001ae,0x23c016e380044]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 204 1317 [0xef76298296e46333a9,0x234b3e42ee5bfa691a,0x349df56e42eb649a26,0x70b8b92263321a0d26,0x9c6885d6f3edfe50ce,0x95b5ee9328fc8d88ba,0xb14a46df3c5afcc324,0xa96b8911d53a510b94,0x9a68538cdaeae13725,0xa93be9bd5cc637af28,0x9ebd9f379a368d690d,0x7a34ea72acfbcb7a89,0xad31998cee76caa589,0xfba9a4696ae26e8a75,0xa9a26234b3e46f539e,0x5139df4d5b574934b7,0xe3798dd4b143419d28,0x9ce456db13121a0d46,0x5ce7f52373e528d141,0x62fbb746e40daed96b,0x8f0ae73faeb26036b4,0x352d6]) (by decide+kernel)
def stopd7_38:=stops 40 [0x639c894016e11e00a7,0x801ee3800579ce3805,0x2acf71791c00f5103,0x1038024e002acb71c0,0x3801ce48700489392,0x8bc8e00728e0090e71,0x8e00156738e006f273,0xe738e2158e7225205b,0x24e4840e20938e2015,0x39c40e2073921c908,0xe3132ac71889563921,0x97638c54af2496e4f8,0xe15e558e0a72ac7053,0x78e0b92ac705c97614,0xe0b53bd2e47f1c21e5,0x81c1aa778e4b92bc40,0x95e387cc8f1c292578,0x124bb27c718b]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 113 1384 [0x5d4b9dbd76cb6a2e75,0xf9d6cc45b51e15c81b,0xaa5291d8b9db5bcfb7,0x50f53ceb59769ee8b7,0xb1ffca0b2cb011a793,0x2c4f43d5d2c9b4bb5b,0x27b0eeea0469c9e749,0x373b7f74765f6f329e,0x362306b92d6eb8bca3,0x54ed10b27b698b9db5,0x234961cb4ed415181,0xb84ede87ccb0e9d8ff,0xdc8199f92a610617b3,0x85edec0]) (by decide+kernel)
def stopd7_39:=stops 40 [0xf2ec5e4417e38984af,0x91038ef1c4925d8e37,0x7e881c77ce1038ef17,0xe9881c77881c5fe779,0xb1c25e55881c386778,0x7f2ac707495e38344a,0xe38aa4af1c492558e3,0xc6578e1bd2bc71d695,0xc713295e38ebcaf1c4,0x48f1151f85a8e3192b,0xe91e3f0aacb500287,0x2881ea03e0a3d45cc5,0x417c207a8201f0f5f8,0x7e0a1433e7e1138a3e,0x7e0a31b3d45cfe0a3d,0x505f089cf92271432e,0xf91731432c45cc50cb,0x42e7f0f505f050c]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 77 1385 [0x8ad8724483cd9cb97b,0x727f811a0aee0aec33,0xf92f8af20af0338ada,0x70ed859f9f3cd9cbea,0xdce62bb1c9d8ae0727,0x7f697cee1245713915,0xf4622bd10cbcabe799,0xbd90feebb7478af40a,0x2bd988af81de22bd82,0xe82be82bf82bf02be8,0x3eea2b]) (by decide+kernel)
def stopd7_40:=stops 40 [0xca005f0f905f0c6cf5,0xe1a2e417c347ca0f85,0x4f30463a5b8a31d2df,0x4d1e680464b3400846,0xcd862f8464d1660846,0x70097a5b8cd800c7b0,0xa2df60a207b80d828f,0x5d828df145565b8a88,0x7f609993e12bb09f09,0xe4f886ec27c43760a3,0x828df4b1d828dfd863,0x6c146b80d828df4b3d,0x7c533293fb051035c0,0x5245e30aa46f8a6672,0xc2f8046154917002ba,0xd82881ec0360a3d956,0x8fe0d7a91fc2a2e8b5,0x3c0d4]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 44 1408 [0x65069cb0c1941e72c3,0x22ebabd20214202140,0x46849c2838490709dc,0x428ef27fe8bd8988c4,0x18d8dce0]) (by decide+kernel)
def stopd7_41:=stops 40 [0xd2dc546216e2a218b7,0x7a926c08544b71514b,0x801ee01e06a49b000d,0x2252ec115596e44a0,0x97620254bf225345da,0x517c20a61a5784a868,0x7612a68bb6691fc594,0x3147aa60aa2ed2fd51,0x131451eacd63d804c,0x1ee2000a3dd526397e,0x147b080028fe10288,0x9c2051fc205103d840,0x3a11028fe102870cfe,0x1a228f30024a28f5,0x43bca746f0d11440f3,0x39c41402439c41402,0x6485f8458a2fc41521,0x8b147bc]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 115 1415 [0xeac6e702147797dd75,0xd360e66a37b79c387a,0xa2760d17b374ebd68e,0x68e2d583b70e3ac1fb,0xa807111076c58ab5ed,0xc952ea8ccb46fdfa2a,0x54891b372aa885ba8c,0x69b155489beab12395,0x5ca5f8feb9fc80c54d,0x96376b451da0ed476f,0x31bc6662378ccc42a3,0x8d9bfb0634a4a131b2,0x6a51d01]) (by decide+kernel)
def stopd7_42:=stops 40 [0x8f71058c5f808c90f7,0xb88280882927105011,0xb000eb147f00467147,0xb8758a207b000eb147,0xd19de53aa8af14cda5,0xd19ce0150d19ce0150,0x61a32fc744517ea880,0x71d1145b801d1147bc,0x26a299bcb7011868cf,0xa8c7baa8c5f8074a85,0x150a49c01038a3dc02,0x850879fca8c84bf011,0x7aaa6732ed9c55176a,0xf5418bf18d1fc03a54,0x72dc02aac778200a8e,0x5418f70031a5b8020,0xc02a08939c04454738,0x40151ce015503d]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 134 1417 [0x6447a2facdfd5bd48d,0x9069b164c164801c41,0xc62ca028b26726f22c,0x6058c35a26f18b2a1b,0xe31660165c16344459,0xdf16586f9a6e2c708,0xb2e0b321b35be2e2ca,0x2ca8df1660166434d8,0x203888d203888e2cc8,0x459a00710d9a2cd08f,0x822cd9cfde1c79079a,0xb0afb7af73f9461668,0x1674167003a8372ae8,0x389eed4bd197dea479,0x167cc7ca22cd82cf00,0xd57257d7b942cf0f5e,0x37a2d09ca28ca2d01e,0x25551595ecd220a3ce,0x1d40b441bf]) (by decide+kernel)
def stopd7_43:=stops 40 [0x39c12a2073805558e7,0xea8bb4409519ea8856,0xcbe6751fc2e5517614,0x812a33d507397ea843,0x400a1d93d59dd515ef,0xa807518526a01d743d,0x3100e85064d403a8c7,0x223a149a807445229,0xe5f94fc62fe310397e,0x30d797f186d4bf8c5d,0x50637e3562fc1462fe,0x801570fe702831bf08,0x45f800f7147f0a5c5f,0xc6e85b807028d71611,0x47b8071d0d7002b25b,0xa3de30a0c7b801b51,0x231ee0231039ef123,0x53e]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 123 1443 [0xf26e898752f26f8c91,0x11fba30eb07ee07502,0x689b81d44b4cdc071,0xfb5db794747dbca3ed,0xf0317288181f9044c8,0x352df45c2e03882e4d,0xf9bfa486c6bc2ff490,0x89853628a2e45ad3f6,0x9fb030be6366810a7d,0xf54881501b7b8d3f36,0x3fc51dff9a475373bf,0x8effbd2205406fefca,0x8d8cd8dfeb46f5e4d5,0x56ce6f81b9244]) (by decide+kernel)
def stopd7_44:=stops 40 [0x1186d4f70118bbcf7,0x6e0230d79ee006d4b7,0xeea2316f12316f1831,0x147b808d58f7040231,0x28d7840050645c03c,0x2831ee01c0a0c8bc20,0x28eccd73b10028d750,0xab4b7004ce28f500,0xd401918a3d401da96e,0xdc01358a3d401348a3,0xdc4e400a3dd9e400a3,0x28d7009925b8067b2,0x7d147bc00028d720b0,0xab87b07080147b806,0x70028d1e6d800a3d40,0x7b800f7147b0014b8f,0x40b72ad205b8016114,0xa2068f31442e1ec76a,0]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 136 1427 [0xd81c9bd45b005af0b9,0xb5edd63cb7f3e2d882,0x127010b31c85afba9b,0x1b16d016cc16c82728,0x26ea6cafbecd7b54f,0x2d882d706c59931169,0xd744e50b6a02087af4,0x7d71cdfd16947a6e54,0xdf37f56f516d8a31a7,0x5b905b805b7059527e,0xb661bd5ed7916c834,0x40dcdea2dd02cf851d,0xf6ed8277075f5685b,0xf7916d4379041dbfb,0xe0e26c0710dfa742d0,0xebc9ba8b4201a61ddb,0x4280ed476fec5b60d,0xcfd8b6e1b168837a9a,0xa6fb51168c16e09f9b,0x11d]) (by decide+kernel)
def stopd7_45:=stops 40 [0xcc859fcbf0f71440f6,0xa8eb0455a57823b72b,0x64f501b8764f40a915,0x64f50018764f400187,0x793500e84ecf504007,0xf500e9e064d403a0d,0x326a01d06e89a8074f,0x63d403a707a8074e0,0x452988200e8326aa1d,0xa3540056ba3d410074,0x1d1ab0003a3d482c03,0xe8f500e821cf5800,0x3a3d440200e9350e1,0x9967a8200e8d26220,0xe971ea0803a5c9a820,0xde06bc77807590f500,0x78ef0d70c5f861352f,0xaf17e14778af0a30d,0x420a32fef04e97f]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 129 818 [0xbdf6e2751f9268f49b,0x4123bc820fb4e83b4e,0x85a411eef2089f21de,0x8fb45bb11f6ed479a2,0x3994e84fa085bb36f2,0xe16f83a8f745bd05bc,0x9d3a2e012f045bf09,0x3c9d170497f3b753a,0xa622e100a3866c0b7c,0x9076dd8276e8a440b7,0xbd05c311cefd87b6ef,0xda3433705bf393bf45,0x205c42947ed9f8e7ea,0x9481a1868b8a6b4434,0x2e386d5b42e306bc2,0x158b8a7288b88222e4,0x7fc5cb05ca05c9]) (by decide+kernel)
def stopd7_46:=stops 40 [0x779b2862ec28c274bf,0x189f2950c5f851820c,0x8468627c234317e99a,0xbf7817e57bc0c17e77,0x785f85f84e97f082fc,0x7e52618bf7813a5fc2,0xab1de09e063bc6dc31,0xbe2b218bf7958af781,0xe84fc20dd0df701ba1,0x78f4862fe1020c6fc2,0xc315e11e18bf4cf0c5,0x809d27dc0609d37c23,0x80c2e27d97ab80c7db,0x1be1842cbf0c2e25db,0x8644fb80cc8df04e03,0x992fca5c7f2970c5fb,0x5323f862]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 161 1484 [0x4f921a92476bdfeeb2,0x3facdfb14cd4bfe6fd,0x3a6e3fb67947545d3b,0x8c04398ca8da2330ae,0xdaf8ca7a336bd3119b,0xd1d4c6d72cfd1d5ad8,0x147ff5eed28d24896b,0xac4c5cfd898db3f102,0xfb38a891e5edcf493f,0x1cb384c6ac2e28b91b,0x45ff57a628859318b1,0xc5ad9fe697a369316,0xbbdfbc4e6aa569bfaf,0x2a02a6289c5ad48b8,0xf691b5b9880a808d06,0x4dda0bdc1fd36cf145,0x369aa2d6891ba66a94,0x36fddee6ed851]) (by decide+kernel)
def stopd7_47:=stops 40 [0x62fc3b4317c2fe18be,0xfc319397e64a3f9928,0x394117e1ca18bf3271,0x530bf0d30bf0e51fc,0x100831fc20317f307f,0xb85f020d70fe1018be,0x6801063edb020c7e86,0xca4bf0c68bb0418d1f,0xc7f32b0c5f9948fe18,0xf1f50c5f098862f8ca,0xc65a5f9258fe49618b,0x6862ff2062fccb47f0,0x91fc30dc97e49a3f92,0xfc3dc317c1d618be1b,0x1103e4af4d11]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 165 850 [0xe0d37bb3fefdb3fed3,0xfbfe2f582f5056653f,0x5339fa9ff13f4233dc,0x2ec82e699f176ffd29,0xa0bd813fe42f402f08,0x33a32a7ca17b8cf8bd,0x2f082f19f0b9a53485,0xa825c8466296174c7a,0x63f9fa73f48d51b426,0x7bcd6f7ec4ba0a59e1,0x30d67c5f105f0274a1,0x40a2ed02e714e7debd,0xc7b30d033a50bd20bc,0xf8317c8d79f12e8149,0xde0bcbfff62da15f6f,0x795f117cc2790be40b,0x4f217c0145ec05ea39,0xb445ed05eb3967da94,0x72fd3dc5f30818be22,0x45117451dbf7682f7a,0x76c3a42ed869af6917,0x9a6e3145dc0dc6f691,0xfa6fd37edee22]) (by decide+kernel)
def stopd7_48:=stops 40 [0x9aa3fc40ed2bd34c7f,0x209895e47e3f8668fe,0x6b8fe3c637c40dd2be,0x97884397e10e22a5fa,0xf8438d997e10e5e65f,0xd33f8109f97e1fe3,0x69ae2fdb000d33f440,0xf6804003edb08007e8,0x1000fd10b8bf1000d1,0xc897e22617e1063fce,0x6c02e1fa0125c3f810,0x208b2fc6447f5d70bf,0xf6800243edb00487e8,0x3a4fd48b8bf0090d1,0x1a3e5b02006939040,0x40b8bb400971f6d8]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 180 1524 [0x869959816c4349bcfd,0x7f496ba22e4c34ce9d,0x90352ae3e54bdd7033,0x15272f74cacc0bb19e,0xaf8989e7484c0cb190,0x31b3b285fead92dffb,0xa4fa72a4d293ca9ca9,0x5a6ea0ccfa66702e4f,0x45e9bacf961b6eccee,0xa677899712789a98a3,0xe90342cc0c400ce297,0x41a352b3e06214b547,0x9857b9ffb7fc12a569,0x9cffd95184c4fc6549,0xf457fdffa629e2345c,0xe3789fc9d36e232394,0x7e4ec0dd0dc189a927,0x7364b73f40850dc0db,0xd3a6e76b757c489e66,0xf4dedc0d4d57196e09,0x146aa6a808316e5ac5]) (by decide+kernel)
def stopd7_49:=stops 40 [0x4a5fae345d825c68fb,0xc295717eb8944bf041,0x542b8bf5d30bf0a51f,0xfa6d8fe4aa3fa6c8fe,0x43dc00b489d9ea29e3,0x8274f785b831efb837,0x13b0c5bb8dc18f7dc1,0x6e7720801ae01a04b7,0x2766b806852dda0c01,0x2007b8013b646b8200,0x201b9361e1005b8f08,0x403726a2006e3d840,0x3c0d792700d0e5bb6,0x6b863dc0061353dc,0x602f1ce1460035e49c,0xc20178f701d2f1ee14,0xdc038bc7b80bc13a7b,0xa035e3]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 174 1539 [0x801c1393a5ac5f4dd3,0x9a926a6937da6a810,0x34f10b83939f026c03,0xe5cadfd026c2d60353,0xcc80d8148aa668bdb3,0x5808f011e007109be4,0x2e0e4819bf4e567c8d,0x81c500ca0b6cd7a2ca,0x480d2352c7c4de5a81,0x188df78e0cd1a0718c,0xd7eeadf071e41c31e8,0x4a58a034cc66d101c4,0x7c1d48de7f1296281d,0x6f5e50cf4d3ac48d96,0x8725e4dd4196e88c,0x44df948e99f8e7c1da,0x48ad226e6e55a076c2,0x91a46354ab40ee0f1a,0xdf28b8d021c0774e71,0xcd929b9277a2a64868,0x96a81de04ca6369bb]) (by decide+kernel)
def stopd7_50:=stops 40 [0x4600274f78414600f7,0x46a031ee00d9431e61,0x18f70a30400324e1,0x18f74cd0018d7295,0x82fd2708d0018d708d,0x7e7b807817e7380781,0xcf70017e13a7bc2001,0x787b8079d0f750182f,0xc3c3dc03c09d3de100,0x818f7005cef0326a01,0xb70c7b802930c7bbc2,0x3c0c7bbc0c11273801,0xc0d59270401e0649d4,0x2932dc0173bc3d403,0x7836e7ba2a80787b8,0x738200f0e70036e5b8,0x431ef183743dc03cac,0xe88b80701ba22e0056,0x224f78403a1af08006,0x280dd0f70dd0]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 242 1563 [0xbc3d5cffb9d761c3f5,0x90503c02981df3ee37,0x40f08a6e4917bee32e,0x3c41b5372ff9a5f53e,0x638de7def25a9abfd0,0x9ca67e2f1a9532503c,0xa07902431b76307349,0x66aa8bd80870a9ba67,0xa53518d2d620794c6a,0x3e6aa2969335158cdb,0xa95f35d519bba2cf94,0x62169aa81e604d2669,0xa255456b85d1bd79fd,0xbc9b9355dd79479773,0x40fc9734dee7aaa8de,0xcbfe99d03ce1bc9267,0x90c6e6d9ef620f406f,0xe81ea319a4e07a4d42,0xbc535a07ac97633d38,0xf609f53318a5e753a5,0x851daf20f684e7a40,0xd595aa3a20f10724e4,0x9f9deaba3626e5e37c,0x8d4fcaee41cc01ca11,0xf7046e6c8ea7b8f934,0x6a50281ef1e9232f20,0x449503e01b9b24688a,0xb6ae2333b198dbcb6a,0xf8826531649455d13e,0x3537d0540]) (by decide+kernel)
def stopd7_51:=stops 40 [0xbc25018d78418224f7,0xe3d20031ef081000c8,0x200b7840801af09412,0xe0031ee99e0031ce3d,0x304ea2e11e0031ce11,0x274f700e0274d700e0,0x33004aee0326a18224,0x380c2e299802f57019,0xd7863dc0061713cc0,0x60893dc00610b3ddc,0x750e031aea1c063ddc,0xe033245c10070191,0x5eae0f3004aee0f5,0xae0042cb700e05c4f3,0xc7b8070c8d70401c1,0x8a64f70052e5b80297,0x5fc31ec00a64b7001,0xc9431ee003b431ec0,0xc0063273dc019296e0,0x3272d]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 236 904 [0x3c93519241930192c2,0xc818bc186c1864dbc4,0x99ae228281e506f18,0x93836319830e032683,0xd117ff5193c570f2c1,0xee0d43cc1e375e461,0x6503513fc12f8121c,0x289f55c4bf03b904f0,0xcfa3aea2601c9babc3,0xdf786520630061f39,0x1b632982a4028301e7,0xc0caa0ca80c3e72306,0xcb00cae079c0c180ca,0x6a32a82a1832317050,0x2b03290324032c9705,0x65331c548065a36ea3,0x50f3cd465a065b3dd8,0x78ada865d065c09e6f,0xe6c65f1e67ed9b3719,0xee33000c65c196afa6,0x30695b532b5f41a2a9,0x26831974155c6528de,0x8c433081e80c9d232f,0x3d1193ac465a06620,0xabeea331833094c559,0x23eb254dd51be60aa5,0x660065f065e050703d,0xc682233206e6c5bb0,0xccc3cae1e983328c8d,0xdb37a8cc66a333888,0x6b735f51fa6f6d119a,0xfbb715ca26a233406f,0x3aba21dd03348db51b,0xd642b54466a2b0a3ba,0xb4f1fb8deec7d637bf,0xface34cfd76e3f6f7f,0x1dbd41ce354d9]) (by decide+kernel)
def stopd7_52:=stops 40 [0x312f00316e77618b7,0x6bc31ee1822591cf0,0x31719eea02b431eea,0xba80d58f704a031eea,0xb87282007b872800c7,0x987b800d30f70e5005,0xc200063dc04c2dc100,0xd84000c7b080400326,0x9a800d70f6040035c4,0x9a004003266d81000c,0xf70018d1e608006349,0xc6527b865c5b820cb8,0x65618f7006525b800,0xc004c431ec00cacb70,0x3dcef4316e007d431e,0x5a7b8024b2dc012586,0xc818f70065a5b800c6,0x49a18f71c10c5b80]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 296 1591 [0x5832515850cd6153db,0x4c740fe0331032d832,0x38cdc0233686dd0cd8,0x7206710670066f0b18,0x119d019cc98e81fd06,0xd4663066e0675066e0,0xcf06a33b833b18ff75,0x7b067a0dfb30d0cf20,0xe260ad49c67d067c06,0xfa1a0019fcd4677067,0x60d040cf60d021bf65,0x1c820001a84bd5a8d0,0xa034212d53d8bfe0ff,0x7b3eff8d0c0d0a6a06,0xf964c2a5da03500758,0xbfe33f0f33c46871ff,0x31003207a34418b7de,0xa07fc1990193422f60,0x64034492cd3d7fe5a,0x37c68c33e34583450,0x7b9f1a347998188019,0xeb9e619341950316,0x4bc54b152ed4fd4064,0x9f6f8c800cee7cb2c3,0xb407080ec033483281,0x1c1be5e8d1062bbd4f,0x33e34803479a81c20d,0x8bdb903d0038478691,0x58665064e0de7c6410,0xf069301c469200e13e,0x6f9cfeabc51df4f467,0x2141a547fc1bc34a0,0xa10e5ff1a0037f6f71,0x8a1a501a38d511a241,0x539795c697069636e5,0x9e1a3cdb377468a068,0x93786cf020c1a6095e,0x1a4008084468b06863,0xf4c6991ee34b12b503,0x1037c84067d040f91e,0x697255a1a541a4408,0x234d0f4699069800ec,0x6822801d80d380d367,0xd917b7208a007604e,0x501d9066a0666064f,0x4bc54ab52f54fd5f42,0x467519e0fffafcb265,0x9aa3aa28ea34e88fdd,0x98d4a943339cea34e,0x103]) (by decide+kernel)
def stopd7_53:=stops 40 [0x6e0030dc9ee00934b7,0x63d80075863d800dc9,0x2006b806892dc007b8,0xeccd768b005b9d88,0x9c01df96e01344b704,0xd41000f939c0440f93,0x1eb0005431c1002673,0x44944020151276c02a,0xe096e0134cb76c0805,0xed39c0440ed39c01,0x100d493803c32dc10,0x4d27ab60403524a2,0x4009acf5009aa5b82,0x6e5c200b70111264f7,0x43dc0440d73dda3401,0xad3de22e2dc33404,0xb4e04f70cd005b8668,0xad3cc01c18569ea002,0x15a49e79a39800]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 153 1665 [0x34103916d8cd349e9b,0x12cc634dbde62d8ed3,0x4123af71378c1cd237,0xd371fbf76c1d41d41d,0x818e0d3c33f69820c3,0x8d401d67683b469f31,0xc8d3e4387b608d1b60,0x75e7efd3b8edfb77b7,0x6c22239041dbe59dbe,0x78ee27747a8da66b3e,0x20e11184f2f38f3c9d,0x35183511a816c0d427,0xb9cf816c04481a3520,0x52861d1b6fea97aa62,0x5bfa7a35319f799e23,0xd42037bef9440b6353,0xd81563c3539b68ebc8,0xc0898e7eeda3c8d446,0x3a35388831a8]) (by decide+kernel)
def stopd7_54:=stops 40 [0xd3dc034796e15ab8b7,0x9ba5b8e0c42dc0444d,0x7100221ee008fcb700,0x73808990f701104c4e,0x7cb700d225b80881ba,0x3dc82c026f9ae013,0xc0007a862802dc3160,0x5ee799c2c0007988f,0x1600035e0006463c00,0x7e0003560004c935c3,0x2f734ce1600034c4,0xb71e300538f1802de0,0x9ee19a0141eea021c,0x42369eea1716e0141c,0x40b096e0142379ee01,0x3dc400507b804d72dd,0xb9ee0140759ee0145c,0x3dc00439519ee01407,0x12980087]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 180 551 [0xa757ca446a4089cdf9,0x700e46f3af20faf3ae,0xba9b8f2f0d501d361f,0x19b0d759fd3d4de753,0xf8d5403a8d521b0fbc,0x7a356188d561b0fc0c,0x6771aa4443f1066d35,0x1d04eeee56db23569b,0xa771aa819b8d7e8d5a,0xc1ab8361f9833999ff,0x56706b006aa01571ab,0x3a0ae2d08c6d02ae6c,0x6b10d8d5c321fa03,0x35571acc77286b206a,0x417729dcadb69686b2,0x918728e7f5fa35987,0xa026283531ceba898a,0xe3dc43f606780dea35,0xb506790d8cec1b88ce,0x36887ee1b27d467706,0xd8cf44ff119ec19f0,0x4750fe019ec07d467d,0x119dc7b887f20cfe1b,0x6820d8d001b19d837,0x51a0c3633d13fc467b,0x1ccfc6b806b706b63]) (by decide+kernel)
def stopd7_55:=stops 40 [0x45681ee1c20021cf7,0x1152dc004388a9ee0,0x1cbccf72f10010e7b8,0x873dc00438d99ee002,0xa33dc0043d63dc1000,0x7b80693a07b870802,0x7b802eda07b80475a,0x7b80387a07b87f80a,0x39ee1fe00b70ff0e10,0xba3b870803d438401c,0x81ee02e503dc400a07,0xd9ea003de81ee003ae,0xf9ee08012c9e60800e,0xd33d8109f96e08009,0x9ae3ddb000d33d4400,0xf56c201004d4006,0x8026738402009ab61,0x801a4cd0080079a010,0x15a7b880068f3100,0x1000833dc4005c7b88,0]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 238 1721 [0xf2e479234feeebc9ae,0x98c517d00e2045223c,0xae03730f5631725c89,0x6eac69fb7dd0eeebc9,0x371b92c78d3fe71972,0xb9c70c696364d1a26c,0x2a80bb022a0dd40bb0,0x3c4a541aa00ab26b9b,0x1766b00d2c14f73ef3,0xbba811e72267b1f268,0x8d8b98d236364d1b06,0x27410753362a69fb7d,0x429c8370152013617,0x5231b010a720548c6c,0xb19ddc263302e78d81,0xecdd7f933299cc4fe4,0x36e1d36b7d5bd71b7f,0xe6d0a89630abdecbb9,0xc49e866ddef826acba,0xcfbe0da7b5201e8996,0x53527736753e54c6ba,0x5f6854ab03b706e418,0xa405c942c44f234a6e,0x68d4bb0211680c9b9b,0x32a36679045c19a537,0xdb3e46bfe0ea03d1cc,0x7146d6d3a34b5b4ea6,0x1b3e69994c06]) (by decide+kernel)
def stopd7_56:=stops 40 [0xe200323dc40200c927,0xec4020093881c08024,0x2000419ef384003d42,0x9ee2004c3dc004196e,0x9ee0802709ea2000d0,0x71350092e1ec0800c8,0x6e1eed805c3d5b0201,0xb8c92700bae1ee002b,0x24a7a801912dc100,0x1167b82001a27982,0x6800243cdb00487a82,0x27a8048b8f70090d1e,0x98b6003ee7a82001d,0x68f540d801e281b020,0xd1e2d81003498b600,0xb9356c002b4f56c0,0x7496ad802e3d5b02,0xad3cc1004e33d4,0x2000b8f3400802e4cd]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 285 1750 [0xdb3502342e75e51d51,0xb881b84d46e006dd06,0xb1aad6ab46a258c4a1,0x6199f2a0630802a0ca,0x6e4015329b8a230dc,0x81ba0c46e706e606e5,0xea06e920ca5a6b501e,0x7a2c5a876e416306,0x74b4549b67c0ce06e7,0x2a75b9cf819c045841,0x4a7fea0bab12ad5ab4,0x58d7b26cf33c46eb11,0x82c3a21a86ec06de08,0x2b4c6567e4d80c806e,0xb0a81dbebaf204688c,0x70ff9af73eff831bb4,0x3cb3ef471bbc737237,0x363781cc2b3388dda0,0x6b9f06f7df28e7f5fb,0x6a0db1bc378868ddc,0x573abff82cf4dd5ffb,0x6f30e83c8de46da2fd,0xd403541bd01bbc7ce8,0xde613fdfc9b1bd81b,0xdea13f9c60c6088de8,0x19e37900f206e88e08,0xe7eadeb8c0850dc6f6,0x80f118ccce3e76d34a,0xe37c988df00dee2237,0xbe6da3ca98e80be02a,0x76eef6c1db1bdc2780,0x3a6e37d0116888286e,0x2a05818602f976741,0x1b1be0e422e36e0aab,0x37e1b7aa3c8df600e6,0xf4075b3637d1b6ae0e,0xe9fd95f507e419b61b,0xf02ace76c6f9209aaf,0xf8dbd4edd83aa3ce30,0x37f9f4dedd3db4791b,0x55f53eb010673b732c,0x411]) (by decide+kernel)
def stopd7_57:=stops 40 [0x55e69310400abcf5,0x2e3499800ad347982,0x419a00f700b8d1e608,0x400294f7040093cf30,0x14ab8f700b8944f70,0xf700ba61ee00294b70,0xe70400374e700542b8,0xa70400514e704004c4,0x2553dc026c96e00514,0x9b65b802552dc064,0xf205b8a78ee0053cb7,0x78240b704403e4e73b,0x9cf0c816e083b481ce,0x1ea09a54b7100886a4,0x1ec0896481e60876c8,0x68f3402081e62034c8,0xc3d82ec40220938820,0x81e60834481e69085,0x242068f3409]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 174 562 [0x5cddf20ed9dbbd41,0x6fa299bc33adfd2238,0x47468b07013efd3674,0xd79fa20c834c85ca55,0x67c70006fe17da1bec,0xe06fc0e83cbcff8d48,0x437e9cb3150c6f106d,0xe01f5cf8e020dfe2b7,0x60381020d98c70206e,0xa8d3633148ad2b7434,0x6a0d1867c70339dbfb,0x404cf041c1beadd04,0x71be3830f331c14c47,0x46b515ba170c70a870,0x5ae8708068c0d1b7cd,0xe31c206f883a67d6fa,0x11d598634e034d00fa,0xb8dc26bf76c6e006e2,0x6bca28ebb638488fd3,0x43d37a89e2083c0d3a,0x6038583850362868cf,0x20ed979db2b2386838,0xdca21088e38712a20a,0x38792c336211128374,0x1e4dc195104e8e1c4a,0]) (by decide+kernel)
def stopd7_58:=stops 40 [0x426240e7041ba40e7,0x7c40514a70440514e7,0x57a2042ea678b29369,0x97e08204f1ba2ea65e,0x297c2ca1025f0b2840,0x4097c9ca1025f0409e,0x8409769d232a57a738,0x5d6b15e2ea9d657b4b,0x80812fda6c7f6991fc,0x17610370be101025f0,0x204be0eb0812f8204d,0x44083e4cf69d1fc3dc,0x442015443c3243e4af,0xd2bd1020ed33da7c7f,0x83ed10805a90f0c90e,0x8964db4420d1f68900,0x4020123609a849f440,0x42011a46d120106da2,4]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 85 1807 [0xcdf2f648c33b94a8c3,0xa8dd554ab7b36ae8f7,0x230f37cf0f368c3d17,0x46e9aa76a2f6064769,0xe30f360ed463f4a31f,0x28ab7b67eab8fb3b4d,0x7aba29bba2b9e41d5f,0xdcbee6ae45fa8f26ee,0x23cdd202e414]) (by decide+kernel)
def stopd7_59:=stops 40 [0x1020d136d1081c090f,0xd8538f89768902436d,0x5e087c4f19e1723e25,0x9cac4bb6a31fc7c6b1,0xbb0a7c85d880a72ec2,0xc85d880b92ecac42e4,0x8f1ccf049da78cf0b9,0xa8790d04783e4cf047,0x41da78cf6a51fdb02,0x106e9e33db023da90d,0xe083a4f1ba8041e36c,0x47f0435a5fa3c88795,0xe6a71fc10879a3ec6b,0xed5637b548ff9043cb,0x588fe9ded5e5fb568f,0xf1043a5f880b5347db,0xd663f881ad2fd15c7]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 89 1810 [0xe0c206e808bf41e4b9,0x997d6c372d3ff856e5,0x61c2f774df1061b92b,0xe1e76ede5ef6ed8594,0xec371d01720a4c30ce,0x132de4b9e4a97be55e,0xb0d3ca206a67fb92a9,0x67e40ccfccaf74d30c,0xcb3f570d53cad86e2a,0xfbd3]) (by decide+kernel)
def stopd7_60:=stops 40 [0xdc7f6b51fc8746b4bf,0xc70f92bdf020f933da,0xe8e208af041f328cf1,0xe80107c9d6d8107c9d,0x7a75826b92bc405495,0x5d8fe1522fe5582a83,0x95ef8107699ed7a3fb,0x457820ed94678e3876,0x3b4eb10083b4ee48f0,0x4f11fd3c427cbf4008,0x8eb6bf1fdf0805a90f,0x49a8eb04d8257a011a,0x1042a5f080442a7f20,0x931068fb0442a68fb,0x54b6195a1262070cfb,0xfc40c097c152d8a538,0x88f07da011e0fb6c71,0x9e643e578e9]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 95 1694 [0xb0decd8729a7411039,0x98218fca408c92ad3,0x260d72c034ce4e1264,0xcec33b2cbe01a9650,0x3967fbfdd683f30fef,0x58677ee38a90fdc715,0x77856c238a9b4e9ab6,0x38febd238b14a3c28e,0xae798e2c33f238b14f,0x2788f9de9e6ad9e68,0x2e1b9bccbf33517e7f,0x318e]) (by decide+kernel)
def stopd7_61:=stops 40 [0x5f8f5d62bc7ad3d4af,0x7ee17c2027cbe1013e,0xc1d613e5f04f9a2ec2,0xbf101ce5f87b84f97,0xee1be2010739be1cf7,0x41f68010739b60839,0xf1ab87dbe1068fb7c8,0x36df20106d826c927d,0xd9a2ecc1eb15ef9024,0xc2fc407a97ed963f87,0x5b86f88041ea6f87ad,0xd9467a0041ea6d820f,0xd1db3d5008946d820d,0x6cb9043b6d9e7a826c,0xb62592ec76cd172807,0xd16680f24b304da25b,0xfc3623f081b12f8f24,0x13840699]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 142 1816 [0xed63a41decdcdd6262,0x22d47d1f3f49bc8b56,0x8dd69a0e8fb4ebfe8f,0x74ff83e26ebe39fb72,0x6dd1a49a6e5749cfdb,0x41876daa37031dbff,0x8a49b9bdaf509bdb14,0x180b925b52bee05492,0x1da2f0a381ba2d96e8,0x10c45d7c73f6951d86,0xae6eb967ed1a79ff02,0x6d0a140d5fbff68d1b,0xf5081720191fa04187,0x6c745051041d56d6d9,0xe54f329665a1076a34,0xa3c69b64929efa5e6c,0x73ce6d884c2]) (by decide+kernel)
def stopd7_62:=stops 40 [0x6c20fb4f91ed3dc7b,0x5f080e92fdb08347da,0x74a5db61038ef101d2,0xb413841f6213ecbb10,0x7d88042b67dce1068f,0x68bb305345d88041e6,0xb1037a5f201068fb10,0x7d201038ef402070cf,0x75a01037a7d20109fa,0x32f90080a93ad0081c,0xe34778e988347d8826,0x841319a3e90082ec40,0xc42809a3ec427f9a3e,0xb2fc413297c2071a3a,0x2140cbb1074e5d883c,0x9dc23217c20106e9dc,0x822bc40a295e201098,0x174]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 161 1745 [0x91e69059cb984b9141,0x6d639461236aa9e59c,0xeaa65061a65869259c,0xe808d8a4ee11b5ce67,0x7c13b671b60e67da08,0xc11b64e423a09846c1,0x980bfcd32830d3cce,0x3017d9cbf4f30f2fa4,0x8f05f5a2d328acf481,0x3c7728db66b2fb3d23,0x1c78a615604c108e24,0x7497f9e74f204c12eb,0xc9de99ff9ca2d2af9e,0x34b3abe411016f30f3,0x28f9fa65ba7728dba4,0x167941869961a65cfd,0x1b848651b806746995,0x1ce51b88964c91c3c]) (by decide+kernel)
def stopd7_63:=stops 40 [0x9c2056cfb9c203a4fe,0x773840799f62056cbb,0x32be7081933bc40799,0x73a5dce10296778819,0x886d52bc436995e3a6,0x2fc436b95e73e3865d,0xcb70be0e9b85f0845b,0x5d8929a2ecf2ee17e4,0xdcd176813e4bb6c1a2,0xf90e9345da00e92ed3,0xd17680aa4bb6c55e68,0x76db23da03ad2ecaa4,0x37a75a02632ec6f4d1,0x18c97680994bb0a904,0xad0642ed0020dd3ad0,0xad0021313ad0025053,0x668fb3af345da01452,0x4db]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 149 1823 [0x5f5b5232f67c797962,0x68bf5b573227105dda,0x6b5ae64b515893c165,0x4eecb67fad6889776e,0x30999dc5b93feeb51,0x687fcaac08d1ee9789,0xa657b267e70b7b2204,0xe32e7dee903739417b,0x5a445e5cfd654f6aee,0x163b05ffc5ff959592,0x82cfce9fba2bec7416,0x6486a56783cabb13d6,0x4adc13b279d83c9b55,0x62ca5fe56826cbf2c3,0xa1f261ffbf35accbf7,0x6f6cf2c21f67267434,0x19fc930440961e]) (by decide+kernel)
def stopd7_64:=stops 16 [0xa3acc64d1764ca68bb,0x989a3af21a2ec106e9,0xdba28a578a29a2ac10,0xbb507c85d8a29c495e,0x6e12edb7f217791424,0x88a87976a1aa165de4,0x190344bb12fc85da]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 36 1801 [0x2a30d1855f3da7769d,0xc97b45ef6bd9306127,0x482bfa89288e201424,0x12a30c724158e]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ stopd7_3)) ++ ((stopd7_4 ++ stopd7_5) ++ (stopd7_6 ++ stopd7_7))) ++ (((stopd7_8 ++ stopd7_9) ++ (stopd7_10 ++ stopd7_11)) ++ ((stopd7_12 ++ stopd7_13) ++ (stopd7_14 ++ stopd7_15)))) ++ ((((stopd7_16 ++ stopd7_17) ++ (stopd7_18 ++ stopd7_19)) ++ ((stopd7_20 ++ stopd7_21) ++ (stopd7_22 ++ stopd7_23))) ++ (((stopd7_24 ++ stopd7_25) ++ (stopd7_26 ++ stopd7_27)) ++ ((stopd7_28 ++ stopd7_29) ++ (stopd7_30 ++ stopd7_31))))) ++ (((((stopd7_32 ++ stopd7_33) ++ (stopd7_34 ++ stopd7_35)) ++ ((stopd7_36 ++ stopd7_37) ++ (stopd7_38 ++ stopd7_39))) ++ (((stopd7_40 ++ stopd7_41) ++ (stopd7_42 ++ stopd7_43)) ++ ((stopd7_44 ++ stopd7_45) ++ (stopd7_46 ++ stopd7_47)))) ++ ((((stopd7_48 ++ stopd7_49) ++ (stopd7_50 ++ stopd7_51)) ++ ((stopd7_52 ++ stopd7_53) ++ (stopd7_54 ++ stopd7_55))) ++ (((stopd7_56 ++ stopd7_57) ++ (stopd7_58 ++ stopd7_59)) ++ ((stopd7_60 ++ stopd7_61) ++ (stopd7_62 ++ (stopd7_63 ++ stopd7_64)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 stopl7_3)) (LevelN_append (LevelN_append stopl7_4 stopl7_5) (LevelN_append stopl7_6 stopl7_7))) (LevelN_append (LevelN_append (LevelN_append stopl7_8 stopl7_9) (LevelN_append stopl7_10 stopl7_11)) (LevelN_append (LevelN_append stopl7_12 stopl7_13) (LevelN_append stopl7_14 stopl7_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_16 stopl7_17) (LevelN_append stopl7_18 stopl7_19)) (LevelN_append (LevelN_append stopl7_20 stopl7_21) (LevelN_append stopl7_22 stopl7_23))) (LevelN_append (LevelN_append (LevelN_append stopl7_24 stopl7_25) (LevelN_append stopl7_26 stopl7_27)) (LevelN_append (LevelN_append stopl7_28 stopl7_29) (LevelN_append stopl7_30 stopl7_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_32 stopl7_33) (LevelN_append stopl7_34 stopl7_35)) (LevelN_append (LevelN_append stopl7_36 stopl7_37) (LevelN_append stopl7_38 stopl7_39))) (LevelN_append (LevelN_append (LevelN_append stopl7_40 stopl7_41) (LevelN_append stopl7_42 stopl7_43)) (LevelN_append (LevelN_append stopl7_44 stopl7_45) (LevelN_append stopl7_46 stopl7_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_48 stopl7_49) (LevelN_append stopl7_50 stopl7_51)) (LevelN_append (LevelN_append stopl7_52 stopl7_53) (LevelN_append stopl7_54 stopl7_55))) (LevelN_append (LevelN_append (LevelN_append stopl7_56 stopl7_57) (LevelN_append stopl7_58 stopl7_59)) (LevelN_append (LevelN_append stopl7_60 stopl7_61) (LevelN_append stopl7_62 (LevelN_append stopl7_63 stopl7_64)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2576=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 302 302 2576 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2576) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0xa3f860ce97e30accbd,0x19c0f5003381fa3380,0xf701332fc6703c7e80,0xc1ea006583f460ab07,0x2665f8cb078fd0032,0x87a801810fd18c0bfb,0x8421763021e3f400c0,0x65f92d842fc2262ec2,0xc147f021810ef0826,0xd680061ead000c3f5a,0x1b257b44c5db41878f,0xfda09997e4b6d0bf68,0x4c8c2ff90c2ee40c2,0x1ea006183f460a307f,0x6305d8c3c60fd0030c,0x1de26660bf25b305fa,0x430c]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 296 302 [0x4f3b4791d8b66e3b3b,0xfec8c466db227a35a,0x13b17b49e66276c3b6,0xe1c4c4cd1ad3b3acc8,0xf9f8c20ed278bdb0f6,0x257ff39d179f3f73be,0xcc6d5d8b250f3ad431,0xc4a1bfd9e72773bbed,0xeb51e254d6e989b7b3,0xc1973effc49cda6bb0,0x4b30dfe2f9c196ba79,0x9f53319cd09418859c,0xc5b89247be0ebe794a,0xc4494240f893d68981,0x25d8c3e1d5c0e58b8c,0x287830a240f8c9e4c6,0x29e354943c187de51f,0x31353438b3b9b4c4a2,0xec12347c5c48cd2cd4,0x43fb7b9114cdce07c7,0x451ffecd22650e24e7,0x4fc6cc8fbf7519107c,0x323efca15a2663120e,0x703bbec8cc4e6d4b1b,0x45668498791b23efe1,0xe1eac94d66bab51935,0xc1c3cad89e4890321f,0x9b1a126369912296df,0xe0a23f94a6a98]) (by decide+kernel)
def stopd8_1:=stops 40 [0x2c7a801858fd1890bf,0x284b17630b1e3f400c,0x2c5f86c962bcb262ec,0xfa33f176584ccbf25b,0x3c7e8018b0f5003161,0xaac4c5d850ac2ec62c,0x4c5d920a12ec900187,0x7e487b49f241b25f92,0x4605795e38615e3861,0x22ec2869176006523d,0x5243fc604a8a3f535,0x8fd18a8bf18a851fe3,0x51e3f400c147a80182,0x28451763028451f630,0x517e293176305263ec,0x1ed144f8a3cd2fc364]
set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 255 381 [0xdf7424ec7ec1af962e,0x24999de4f15bffa9c6,0x27bbe174b76a667794,0xeefc749194cb496353,0xe1a4177d2ef0696fdd,0xecec587f6f72715f4c,0xbcb5132349e968b918,0x78b92cd1998ec9fb70,0x17ed81ae8b5a8cb5aa,0x7b27298593753cedce,0x7749994d0624ee9217,0x931254a198ca3d499c,0xf259e2ec76d47a4313,0x8b8ec5920687251e36,0xb9143615bf2302490a,0x8514764e6b9e66d73f,0x59b26b7dd309289389,0xc4adc85e7ca9cd3a17,0xc0f547c2b5fb319659,0xb10342e4da65f6f339,0x6da9d44e916cb6277e,0xc5a1895613b17922f7,0x79b58b58917a7a0350,0x189a7953d01a216296,0x90b14b3cdad3fa3c5a,0xd4e3c4527b9fccc2ee,0x5269e2c9d68fc7f85b,0]) (by decide+kernel)
def stopd8_2:=stops 40 [0xfd043051fe2885c9f,0x40c2f400cd47e80a83,0xf50032b1fa0800c3f5,0x63d400cdc7a0019b8,0x30284f5003031e8006,0x1898f10030284f100,0x7a80181b27a804c588,0x7a80183da7a8018296,0x7a80229187a801842e,0x461ea0066a3d405418,0x8830f50033c1ea0021,0x28187a80181127a80,0xf5040061ea006503d4,0xc7a8018c8f50bb0030,0x7d513185e9c1f400ca,0x8c3da8fda830f1fbf0,0x1ba0861e37410c3c7e,0x18799]
set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 308 444 [0x23426644dd88d89d72,0xb72c4ed693c1a3ae7f,0x42e4fd8c3f0b9ded5a,0x5dc76edbd1b1094f6c,0xc8a59dae3af5a2e4b9,0x62078ebc812d44d8eb,0x2793b5af76a7ac4e8b,0xb60b7db125526c49ba,0x512ef46ec72dac1b49,0x273b8c44f2c7570288,0xae2cf6d1e2e76d93b5,0xe72bb6b8a32db46aed,0x893a2a28b5b13f6464,0x97da45ab5abdafdbb5,0x316b89718b52c5ce73,0x519620fcc58f9b12f,0x896d903968cb1356db,0xcb6c81968cfd8b6dd,0x1d460ed9620d1963b6,0xa936d490a30ab1f967,0x5c0fab94d4604d5975,0xacdb6f6a0b2bb13b5c,0xa25a8b3a3229559bd,0xa519345b65aa98fd88,0xdac1b3282c40d12f45,0x2668cba22e89caece2,0x9ada4564f6bb596a96,0xb391903b676c7ecec4,0x5b557236711b116b1b,0x5aacb3cc97fb64ed55,0x276cf3c65acb3ab17e,0x3b57284971dc25b61e,0x3102e2aa8dba859572,0x86ae492a67]) (by decide+kernel)
def stopd8_3:=stops 40 [0x761b21425d8c3d58fd,0x9f614242e5d8f68509,0xb22ec1050976086050,0x69852cbb0d94c5d850,0x4c7da62172ec7b5317,0xd85da62ec1262ec10c,0x183765fa6ac5da6645,0x6e70364bd0430364ef,0x8fe1b29125ba4386c9,0xc8dd97edca1b25fb71,0x62bc106c95e3763f86,0x3052cef2df185f86cd,0x64c7f6e91fdb9c7f04,0xf38d1fdbac7f1931bc,0x9b1fc4cf517f504ccb,0x4123f82a830ef2]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 220 547 [0xf125c4dbf1573b2c61,0x924c0c7776af12c4db,0xadb62671514945f70b,0xc8b624cec89a64b97a,0xb7e32ad894ab1389b7,0xb232195e5589713936,0xe5f51dd458572e5aeb,0x16bb29167a4db6f768,0xc4d188da2d898f6bb9,0x244dbf1064c42caf12,0x1d242f8dbe9226df8d,0xd0f269145c9165e2cd,0x48b920d7f169030988,0xfbdd252d22afe6e4bd,0x93493fe575bfdd527b,0x358ee9078626af1ec4,0x4fbe52693b06cc4d5e,0xae3755d38aa60d1bb5,0xa3555dd54c2a2a55e2,0xc5ecdca95cdaa55a59,0xd8a48c327bdadc505e,0x8963b28b6161adc769,0x8f1876ff6bb0343436,0x23b04587]) (by decide+kernel)
def stopd8_4:=stops 40 [0x47f043351de33e30bf,0x5f880430ff4831fd20,0x810c3f410c487f8818,0xf1fc10af97f38117ed,0xc10c347da00430fb15,0xe1990bf6ed1fc61a2e,0xb778fe30374be1990b,0xfede63fb788fe90a3f,0xfdbdc7f2b3b05fb7a8,0x6578ab01667f542b32,0x7b7d8fedf228bf1c16,0x7f8fedfa3f82a81667,0xb33ecbe47f2f9045fb,0x9a2ec10599a3ed0020,0x3205997ce023f859]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 232 507 [0xa1d847a5db3087023b,0x907f8c6ee1843a03f,0x3e020b0b2afd6c41ff,0x120d3ef08cc0898842,0xce1060f6d6adfac58d,0x1c98f3e11a011390e2,0x49386d8fdc7c5f7fc1,0x211f810688feb50b02,0x23f023e197be5b92fc,0x102400ee92480a2c28,0x4f3fec57d7cb7bc24,0xb261218121076ae107,0x1e5be177b764fea5eb,0xb357245c108808420f,0xc21e02101ddbe17251,0x244189aa422102110e,0x90eac12284c104eeec,0xfe8444421208120010,0xb715593a424302420d,0x42639b0309186675ee,0x3b3b161eddee10f808,0x963a8235022a021709,0xc3b0864269086044ec,0x9a3a6be7648b2f1088,0xb56bffad3d23ad1725,0x42470ec13b0677b568,0xf7f3241837bdb760fa,0xdf7cb0849273092067,0xf37a1a424819fe279a,0xeddee0e1a424925079,0x7649d9d8b0f9]) (by decide+kernel)
def stopd8_5:=stops 40 [0xd2fc012e96a4ba28bf,0xdc015a96e5f63f8225,0xa78bf4456a5f95a902,0xb937802dc9bfd17656,0xe513e4de789f26f205,0x31fc5046f1411fc9b,0x2fc674816e00674b77,0x3a789f4433a4f8cee6,0x3d8ceca27df0ce93e3,0x45f8ee057a8a8fee0a,0x25780a3fd45c7f5171,0x3dc070147b84af02fc,0xf700c5f9c58ffc0510,0xddc0f6007165bf00c5,0xe038063d80700c7b80,0x40381e]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 183 586 [0x81892036b8a364a889,0xf49a3c69dbf52cf52b,0x9940a2353149c77ec7,0xc53b4eb7a9560614e8,0xcd973c9f50bfba93d0,0x953875d9ee259b2e16,0x474919543318958289,0x25ae1f7313f53571bd,0x244643318958683ead,0xaab0df45edf88caebd,0x8acf6d1a19dd985ed4,0xce8a8fc7b69fd4a6b6,0x9309525b76c3a307a3,0xb6d86762c9ef03cecd,0x69c0550da2a4aa8590,0xdb4e02a7bc055f5efb,0x54f14a6b6d3712a02a,0xa3494540558fd67a89,0x6b1db4de80a9c4a7ba,0x26babcc52ffb77e654]) (by decide+kernel)
def stopd8_6:=stops 40 [0xc7fe02ce5f82e040f7,0xd102e06ff00812fdc1,0xc0f1bee123f864f02f,0xe5f7009f2fdc2c7f05,0xf87df02fdc347fe013,0xdb702fc8647f219045,0xa385eb878fe801703e,0x10eff4c0bf091f45bf,0xf91e8bf683aa5782f4,0x7a307784cfa2fd22c7,0x23f8ea962bfd242fc1,0xe48754bf25eaa1f6e2,0x77a2bc77a2fc919893,0x263ffaf85efa0af2bc,0x3d0d28a3ec467d16ee]
set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 132 605 [0xd4fd17b489f0c858a5,0x9267fa46c52ffbf61b,0x14a1bb57db4e3b457a,0xbb3f69d5b0cee33a8f,0x272d24ca5eb769d5be,0x8cd0f197a99cc7542a,0x64f0fd3fb8d1818989,0xc21fa44ccf0dcc7657,0x799724d683cef69397,0x39325a0fe60647264b,0xdf9f2b799320307f9a,0x20fa41e40f874fd4f,0x9a3c19525c92bfa903,3]) (by decide+kernel)
def stopd8_7:=stops 40 [0x8bff4a851fe30228bf,0xd0af07dfaa828fbf4a,0x49f331144f8ea8a2ff,0xbd543ec9c7d1762946,0x5faa8c8fb05eaa1d60,0xf05d915fa2efd54ac7,0xfee2a3f82f5e0fb331,0x3ab58af043aa57b8b8,0xbd1fee363fb8c8fe,0xa5f82f468fb11e8bf1,0xbf71d1fce547f0472,0x8c7f7211fdc7c7ff59,0x7f51db05d8251b2bdc,0x7e386a4af7271fdc94,0x72e3f9cb822fd45451,0]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 126 620 [0x7fdc19ff98be68e77,0xc1145d3ad683e73fad,0x6f7293979a3051c183,0x37777cfedb95d0ffd7,0xa76ecc193079056c98,0x9d3f6deedee92941ad,0xe4d76167e7caacc107,0xda383ceea19681819f,0x60d1c4db7a4147274d,0xb7674dd83c1f3e7b76,0x6ece9bbfb6ede9bbc7,0xbbf4b497377b4a9257,0x1b76606bb]) (by decide+kernel)
def stopd8_8:=stops 40 [0xa2fdca47f0435268fb,0x897cbf004be5a92f8,0x45f921572fc55cb15e,0xb801572ddcac7f1571,0xcf17e8855cbf157205,0x7333144f821572bc55,0x2d1fcccc816e66600b,0x2ec9cc513e489cc9f7,0x2732ddcbc7f093273,0x60b73960bd273205b8,0xf0412c1dec2c17e123,0x60bf256041cfb4960b,0x60b7f960bd1d60af1d,0x545583fc854517e233,0x8ab02667f84ad82fc2,0x524b07f9168ab07d]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 117 624 [0x32db0e5849d25cedc1,0x7b5b4ed3a062036b8a,0x33ab51d2b79bdd20ed,0xe29aa4a28afa513d15,0x33218e937ba4a523b0,0x5a8f1660e51343232b,0xc1ecfeb3dacc557b55,0xa7993cacbe46cb41f4,0x525b40c0d3f4815a5f,0xda2e18b3ba70c8be5f,0x3cc1e2ada793c18b3b,0x17cb5a]) (by decide+kernel)
def stopd8_9:=stops 40 [0xb07baab05faa1560ff,0xc0839f62ac103dc00a,0x42ac1fe1262ac1f62a,0x3582ff7582f947c7f0,0xb07b0051f2dc3582f8,0x1ac1ec003583dc06e,0xfc158207b820160f70,0x206c17ee623fd81672,0x1fc326c17e8815837c,0x982b07d82b078df733,0xfe15360ab0a9b05d84,0x13f60bf521b05f39a8,0x760bf7371fc27ec17c,0xff5231fd48c117e1f,0xdb6b05f88b05f88056,0x7391fd002b07]
set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 142 625 [0xf57d2165f5bccbfcc5,0x8a13f00fdaad6f3da9,0x6b35613e85fe7ad107,0x67b4ec335b56c335f7,0x3da5bb71866a9e3b71,0xcd3b75b69e2f78669,0x109fc97933f6eca9bd,0x9320ed16cc127c3264,0xf2676e3f55d2c82755,0xc9ad81283ff604a272,0x9f8561f0a005a8d587,0x6a3cedd47fdda1f870,0xd5ad2fd21fdacfa74f,0xcb993bd45fe74ad268,0xe13c15613d8084fa17,0x6d0fab7a981a8984f]) (by decide+kernel)
def stopd8_10:=stops 40 [0xc21de12ec0bfc960bf,0x80972fda0bd95e0825,0xbc26425cbf097e45dc,0xc5784ba42fc104b983,0x90bd97e12ff8bb17b2,0xcaf1c12e5f923cf27c,0xa487f84b85795e3825,0x7545f84baa147f84b8,0x7c5ec517e28f44bf09,0xe28ff14a4a4f9e78a2,0x7b9d8fe08f44bf0412,0xbdea2bdcf47f17ba85,0x23f84b8c097ee7e3f8,0xbd95ee8a3fba18fee8,0x8fee8e3f8bdd62bc10,0x825cfb1012e5fba4,4]
set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 137 641 [0xe4f65973f5af7c56ab,0xa77e9d031d23bf77d3,0x96fb3d6e329d9606af,0xebd349a75def2be9fa,0x5cb8dbff7f5d4c2752,0xc274b5ef8cb8e13a47,0xf49baf1d6bdf1c7172,0xb8e4963ad17ed6f138,0x89dda749d9d70fd134,0x4527668d9c49f6fd3b,0x82a89deca95a49dd71,0xda4d2782e899e4d5e9,0xcb5ec73e66958d4939,0xa6b70ad530253df84]) (by decide+kernel)
def stopd8_11:=stops 40 [0x7e12e68bb0412e68fb,0xfdd2c7f3991fc11cc9,0xfba78fee9a3f84be42,0xa88fe089fcbf27f145,0xc26e57baa8feea63fb,0xb63fbac8feeae28bf1,0x47f301045fbae8fee,0x9b9a3ed0021373ecc,0x817eebe3f89b9a2ec1,0x803810f5007021fa71,0x1fa88e043f4e04207a,0x13117627a10bb3810f,0xa52fc83c217f80216e,0x9089c2f411c0877842,0xf96a12270b5382a65e,0xe06]
set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 203 648 [0x15a7b932a614a3b2fd,0x5c1c9949c92626a7b6,0x78e4fd9d27249c0cb5,0x4c0f44ff6d655c9271,0x6986689fe2767f51e3,0xa60c1d35bd24a93abc,0xc2344e5f495de26527,0x3383f69d2266727a64,0xdf7cfd7896da60e903,0xbff9c5e7c39453f739,0x66d5d8b2ed74939892,0x488db56712773bbedd,0x641973d24e23626ffc,0x9ad2b626decf1286ff,0xc4b0c56d761d6a3c4a,0xeffc48ad9ec5f52faf,0x7fe707ae92e706bff3,0x7a62b62279dfca1bfd,0x3e865331b5c1a4d66c,0xeef89b591b9f185199,0xe76fe78903cef]) (by decide+kernel)
def stopd8_12:=stops 40 [0x7a10f938c0bdec70bd,0x1c087e9c0988f9382,0xa7021069eb80e043d7,0xa7021529fa41e7021f,0x8769c0928fd7c7021f,0xd401c2d4e0a2fc11c0,0xbd0470bf5271fce102,0x2704f4bd3828bd2470,0xe622e4e622f4e09e97,0x4e5e9c20d2d701c2d4,0x7b50e17a71d84bd38a,0x3385e8429c2f4e0839,0x17a70304bd39e0bd09,0x84889096a71917a08e,0x2f7b09097a1be2425a,0x3e082427eb0121]
set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 253 686 [0xe73df625f60f5e2e3b,0x626df8b3f881eb58c4,0xe53136fc56a32e75aa,0x83496631296d7ff3b9,0xc506d51d8b5eed74f3,0x6b24521b3b9dc0fed4,0x5c0d0589d89bff12c3,0xd286ff5ff9c19fb6ba,0x17e7a49dcfe626df89,0xf1126ed49cb6fe509d,0x67341b1c9bcc46c4ec,0x62319b9eba7eea6d6c,0x36ace28fc7174f7122,0xc4ec81136b8ea40a31,0xcb27bb26ae0613136f,0xcefbec19282c764834,0xf032189c48eedf8add,0xfc48c4263bb7e24776,0x988cc6d75f8b94c776,0xdf8dbf12058dae2408,0x1df324191d9d833ba6,0xf1652bd22623126663,0xca957c64fc5cc9ea7e,0xfe89a07c7d53256bce,0xf11dd6fc6dee5f60f5,0xa49c06bb8e40a3bcf]) (by decide+kernel)
def stopd8_13:=stops 40 [0x410484ed0824328fd,0x77908b02fc244844b7,0x96e1222a65b8221108,0x54cef602a65f86f8a9,0x24421de122c0bf0410,0xb848b02dfb04896e08,0x8f74412210f7084265,0x4b70412210e7091087,0x72131dc244516e4824,0xa5b84888396e12350b,0xf05b84984896e12210,0x20912dc244304b7091,0x96e1fa10b7091645b8,0x81be7bb00df2dfb06f,0x81be73840df3c7ba20,0x9c0042c77844857820,0x58ef085881ce002163,0x2163c77a208]
set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 219 739 [0x7bf94322573ad2fb07,0xc664373d7f72a42a98,0xfda6b799524d683c4,0xfb0ded89fdc9cb41e4,0x53f5af7c4990184c66,0x83d78bbbe9f27b4cdf,0xfaddf76ed3f7be9ffd,0x484dae3f7affa7eb41,0xdfe0f9e9277389affc,0xb64fbc506a679afa50,0x3f7136b2319b953639,0xc4bec7064c993fcf5d,0x22627a60c81fda6406,0xd682ac7e272fa4af8d,0x6a2aa92a5bbb9ddf6e,0x8aabff9cbe07ac9e4a,0x3ab9c12bfe92701b5e,0xf4cd5286ce6a328a1a,0xe569e626d66643725a,0x21a9a228b9add6ec64,0xa8da2fb2631325ad69,0xc347d7deba49cd0664,0x799fba3e81]) (by decide+kernel)
def stopd8_14:=stops 40 [0x1fc2169477be0858ef,0xd32fd80fe3b63ea4,0x97e1a640b7001a65b8,0xf6605fbe0d32fd1069,0x1efd80043dfb00087f,0x821de1124cbfec108,0xfb0e0877f60410cfec,0xfb102dfb002dc7042b,0xf1c3ff6044ff60c127,0xb7007a65bbb18fa386,0x217e32e1181fe40f4c,0x8243bc86c2303fc65c,0x8008c0f7001181fe11,0x1fe882303fc230207b,0x460678208c0ef7c118,0x9302fc10]
set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 346 783 [0x7ac31803171ea688a2,0xffd47533475fa688a9,0xa98a078abff3c7e47a,0x4a2aa5fdb3c7e157ff,0x1668d9c79e2cfde0c6,0x4551bfb5fc31b031a3,0xf15fd9a3c7ef5e18e1,0x6f2eec3c79ebfa3aec,0x3a7dafee1934555314,0xc90c800c7ce7863c06,0x7c34fd86444fc32135,0x3260325350c900c8ce,0xfb0c9c5fc31d031d0,0xc032b032a0d0ca40ca,0x780c78d432e032d032,0x203310330032f17f0c,0xebab2433321bff9c33,0xcbc0cac0cd00c7cd74,0x186580646063e53cf0,0xfdc33335e5b73c3303,0x32035d3aeac9f93f4,0x86c4f3c331032d0334,0x832029a8291595d775,0xf0cc8c619701920f29,0xebba0cd417afdf7d7c,0xc866c066a577419b02,0xbffb5dd2a19b94abab,0x2b486705414aebba56,0x3391eb38e2addfb5dd,0x79b20e833a35938ebc,0x4dfebfe219d9a6436e,0x60cf8d619e819e148a,0x6405219f86f3f636bf,0x630cf8e619d1086800,0xd0cd668684068227b,0x44298a9fbcbf905486,0xd1c0c740d18a434503,0xfe40d19834103480d0,0xc740d280d24f969fa,0x69c069a06982d0d2c,0x60d08ba18f14c5069e,0xa881a8018f0bf90144,0x39f863f637fec26d61,0x1bcfd85acd80dac352,0xa5a7c9eb0cf0e786a6,0x340d000c7c0c804d6f,0x61a99cde0d480d400d,0xe4b6b0cf40cec0c7cc,0xc3d4a5b7d2a7c33f39,0x922fdc35131869c068,0x3cf7835503543efb07,0x1f06404]) (by decide+kernel)
def stopd8_15:=stops 40 [0x2fdd95817e32ec0bf,0xf54c0bf21b605fbb3b,0xfd807897ee9817ea87,0xfd8102dc0302dc0302,0x85ab02fd1302fd8662,0x41cbfa8c0bf601aa5f,0xf849b027c24d817ec0,0x2dcbf601824fb0f05,0x1917e09813ef9817ec,0x408770bb8dec1913ec,0x680021ced00043bc93,0x3bd1340877b40840e7,0x928ef7cd021ded021e,0x7f242465fc80857b40,0x40021fe4820a3f848c,2]
set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 313 854 [0xfceef7dcf449e77149,0x51c507f12d078a8fdc,0xcfee5a7bf62a3bdf10,0x6d73f538ee6ae6897d,0x73d2dbb6beb9eb9d37,0x335ff1870792d07f53,0x96af0a79bee167f70d,0xf5d20f5a571d4fd7f8,0xdd3f206bf8b3726773,0x8a7ebfc5557b522f57,0x245c6e7e40eeaa9369,0x1afe2cddd2165feeea,0xba5c8e42d7dd235f78,0xf9ef23aef4ee2aff8c,0xb41835a0f278be2151,0x17e2781eb455bce9d6,0xf1c748a08a8e0c81ad,0xdf3ef5a47878ad9fbd,0x23b1b1c188595c59ff,0x22f3fe96f49d28fd49,0x62167be94b5b9928d,0xf9a739c4c9ce5ac6c7,0x496a988dc370b3be86,0x2b313b38d7418bcce8,0xca1738dfb8705a276,0x938ee1745ec45ed29a,0x12b17b10d4e3563a50,0x489939acd86d6586d3,0x3d6fb07930a19cd069,0xf89e97d83c51f8b9ee,0x7bb0c9d7f173d6939e,0x37ed55898c5ae4ba1d,0x1f2dcf7b]) (by decide+kernel)
def stopd8_16:=stops 40 [0x2fc904207b920010f7,0x7043bc902087784127,0x8ff0db1fc36c517e48,0x51fe12a10bf095082,0x828ff082921de21a1,0xe105103dc004147b80,0x477be0828ff441051f,0xe821de01d043d41041,0xf0850bf04103c4ef04,0x15e10317c10317e507,0x1fe12817ea0217f102,0x4647f820010ef04002,0xc029496e002563bc00,0xa16e10a16e002143d,0x31ee0026e3d8a0ee0,0x44087b800818f6001,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 528 929 [0x198cb2c506e34eb3b5,0x276a76d7d589c6b96b,0xffe7f16751a8cc2da6,0x3cf1319985b8d0ab86,0x3c0c46616296875d59,0xbc4b87ff8bec81e50f,0x3d68ffaf17395fb07,0x6c92d766254be1fde9,0x62a45bb7f8bc7ed62e,0x62575fdacdd6c92d78,0xb59b867438c4dcccda,0x1b6bfb70bbc2c92ca8,0xed45ad3188d2456e31,0xc9df69ec46debb1c59,0xe8baab329b15b18b23,0x25d50fe4a6c6ee8b3e,0x9c65d50ffac8debad9,0x4c958a5b5fdac8dd6c,0x988c86216555fd2d3e,0x537025d2d75ccf1030,0x3e53fcfd6265a5cc37,0xae7eba496cb9b4cae9,0x92d2428b3a97d6e940,0x9cf4852a481e6d52e6,0x59ddb3ba97d86aa1a7,0xcfd74903b81ec34b4e,0xac5620a9edff5a4d63,0x3d2a81ca5cf59ed8cd,0xf52f4f15429ce97270,0x345053d30e95e6ad60,0xbb3f43aa5973a5e9ea,0x6309534f44a7b279ec,0xa50af7eb7cbc3bb9a5,0x13cc289dcfa65c9bd9,0xd5798562ac503d37a5,0xbc6dcf579bb57a54bd,0x54df276964e6146ed1,0x69924fbdc83e728312,0xcca376dd293f0f7f56,0xff5b5155466d1cb4f4,0xd3a69ce9312b7dba56,0xf5ba97134f96f15bfa,0x253f0d26fd971f4f73,0xb49a4ac4ed1eb4b799,0x99c79fad692b3d4f91,0x745f72e6cbfd93de0a,0x70d4b3d11a9445b51d,0x3bed0d2e4e716d46d5,0xd22fe8e3ae42970a27,0x8a5d5e40f6bae46a5c,0x162e5ead5a273d22ba,0xe4e73c0f72a8d69f6e,0xa739c0f77ae7694d2,0x27b8cbba85acdbd5ae,0xb12f762c1643a8becd,0x55cb460d3d23697e3a,0x1dd7adfec87d1475c7,0x9ce97273c0f46ae428,0xa57a314aed2f4f1646,0xa72fcbd5eb1c14f504,0x4cfa7a7ecaf3b8b9ce,14]) (by decide+kernel)
def stopd8_17:=stops 40 [0xb800811273808810e7,0x21ee002503dc028087,0x4647b820010e70400,0xdc6ac216e0025639c0,0x42073820840f71ab1,0xf0842b1ce108323dc1,0x97e8820809fe89da4b,0xe2023fa21012fc2080,0x3f4204097e8820409f,0x410df440821fe8821e,0x8810433d1020877a20,0x7fa20958ef441191be,0x57a20c90877a20c908,0x10bf4410cbcef0c908,0xfb103085f8f28fe3ca,0xf1f614e10bb0a70878,0x21e37c2e4217617210,8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 560 668 [0x20624732f4df6ac499,0x95da7834c1e8650080,0x3a425c31204320d7da,0x198f537da83ce03c50,0xee221b021a92e21a02,0xb7aec379ab124442c1,0x225c35e03471e886e1,0xd4aed2bc3140413040,0x821192e1e0021c0f3c,0x1879e06281a1c08216,0x3b04333910e810e478,0x43e043d043c043904,0x420441032a0440043f,0xccb88720377e83a604,0x56240e222822202219,0x2a082808064bdd86f0,0x8295da0d8c0c705786,0x43903d003150d0e087,0x5427642cd044704460,0xcd47b5f92ab9107410,0xb222402170f06c81b0,0xf7f26444a0d0444925,0x8e440a040402a913f0,0x581860f64ba112c0cb,0xabb41a701a68196019,0xc042f042413e20f9bf,0x450044f044e044d044,0xe83d103c603a7030c0,0xce4453045201114488,0x21e022a822a09f10c,0x570d11587b1ad72223,0x51110781058675dfc4,0x22c06f32d910c07836,0x111c3443d2588626fe,0xf1c11640d3c5bd794b,0x90b389622d022d1af0,0xb306c3362ed7e4cae5,0x49422c80b2f08b64a1,0xa11700cc8e61933bfc,0x3500330032f030d24d,0x5f045e045d25783510,0xc3c803a9030d046004,0xb1bd732f11881184df,0xce22ceb2d6f7f118cb,0xf3afe8dff8ddc7bf86,0x46435dfe6f9c31635,0xe5488cc7debe778465,0x6f9e18217f85e473af,0x21df9d7f11a0119cd6,0x8311a85fd537ce888d,0xf7ff3aff4a2f53cf7f,0x88d63dce2348bf9df9,0xbd75bc431621e23608,0x8de3c237023690f39,0x6f178d22381f7ce95d,0xf3eb11c4879f7f9b7b,0x8e44223497ff3b3bac,0xf20eb644730d8bae48,0xbad911ac37cbe94cab,0x73c30502f315efe4c9,0x823a023381a90f061c,0xe48187023b823b023a,0x223c823c0239023881,0xbdfc99793f2fbeed50,0x15e43061dba0bd0efa,0x8f477c468046402aa,0x2391bf88da08f808f6,0xbb752f11f811f4e7be,0x11b0475d9277fe5e4f,0xfc41f9f2f5efe6f3d9,0xfeaf7fe76797a1e6ef,0x621e23f823294862c5,0xbfd2c97f7f11b87831,0x7f7dfdec4802579557,0x5879e17b8efff53cfd,0x929b0860e5feb70c8,0xa5950890452b150a24,0x1f39a1c497fc36f878,0xb761d6a3c448321bfc,0xde7781ddd7ce2420f0,0xf3b7b3c41890a437fd,0xb12081218bfe9eb16e,0x1cb30bef4cab9a2e]) (by decide+kernel)
def stopd8_18:=stops 40 [0x37c1043c67820878ef,0x26c7f087ab1de10f32,0xbf1d708578410f2f9,0x5a843bc215c97e56e1,0xa4842f81040d53bc10,0xbc24c21421f6ed63f8,0x410ef3731fc1042843,0x7bb68fe15210af0930,0xef08183e0fb22b085,0x820609deede3f8209e,0x7cbf1c51fc20e297e0,0xf81043fc207397e102,0x67be0410ef7c0821be,0x2b1def823237df0208,0xca9c217e38e10af7c1,0xd4217e1f610bf2a71f,0x824a37c3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 382 1156 [0xe54f890c1327b9f0eb,0x77c17895b7f121cbaa,0xc95bbf0bb3466d7ddd,0x77e99dfd3e40899edf,0x20e57daef2990aefc3,0x487bcaefeffa0d5d12,0x1cf7c48b37f1228122,0xef13777fd62468246,0x168b2cd06eeff08bb2,0xe91891e23952e8c48e,0x7d3ade161d6e34ad46,0x1c73f5e1e34ad1240e,0x248a7ee2489c891e09,0x83124c2fbd05ee7eb1,0x3cc4941e175ebad264,0x15892c53953e0892a4,0xd5d135bcf125ce4496,0x48d573e1d8ca5a1f46,0x3c9f347fb9ad074a33,0xdd2455624a04e9d60f,0x7a5f26b53e0f3875d6,0x4c90fdd5eda7cf1260,0xf1d224d1ac1f3fd9a2,0x3b92eb5a5a076feb9,0xe707973449c049b39e,0xde7fba4de5c077169d,0x747e780ee4b9bf3d69,0xc07ce0e24f1cf12749,0x9bbd47add7e38e9127,0xbfce83f389404bf3ce,0x409424badd4f4dd6ea,0xb4d69bf625186e4894,0x537d46893a4b2ceabc,0x635dab9e03e09f56d2,0x5302528252024d8995,0xe25005dd2ed425382,0xd312a412a012847bbe,0x9b474ded77c1d3e4d6,0xdf12704fab280f827e,0x1f04f895609542d3b,0x2c4ad04ac3ee2511df,0xd4f893c4b3a480f84b,0xfcf2eae9073af407c0,0x7c25cebdd22570b65,0xf0cbb4542e0f2f5f3c,0x3e5bcb895e4bad07c,0x73de8ec3afafc41c4b,0xdabfce83f3a30cbade,0x6409623d2eb6d3d156,0x96755c1c4b03589]) (by decide+kernel)
def stopd8_19:=stops 40 [0x37c1049467820928ef,0x10be092ab1de12532,0x868bb4010bb6c10bf1,0x857880410ef1c08af0,0xb84042b84020877080,0x10ef6c0821de0825c3,0x821a3bd0020875a004,0x17d0410ef0410d1d60,0x8215e3ba10bfc810be,0xb926800ff24d051fc0,0x397e49a103dc934007,0xed0715e49a0e3bda09,0xe48417e4a413e4a417,0x10d147fb40952fc40f,0x2fda2a2bda2a1477b4,0x641ff20a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 553 1201 [0x9663d569f2650ebeb,0x464fa7e9ad07ef80f8,0x9fa6e7503bd35df964,0x4f9defbd12d0d603e0,0x13e744b604b52501f0,0x9f12e012dcfbf7c07c,0x32ce920fae9fd603e0,0xab1874289721dd74fc,0xd7f6844ba3ea6bdb1e,0xbfd9c7ed7e697ee7f2,0x48dd7aa74db9c5bb5f,0xa5e516855eea1d6b71,0x480e636f4cf66eb503,0x2ab249d32d3d64c557,0xab2a4d6b67b434af55,0x12d0575c4bc1589762,0x6a112f4675eaa90260,0xc25f19ad4fd2f32fda,0x41300e625f8e2db353,0xaa4ea3ff68a1308130,0x3e2938aa4080231a8e,0x898655b63cb63069e,0x44c429fb8d2f35afad,0xff1314a9697258c0ae,0x7eea6dadbd9ed84c60,0xf132813241320131ca,0x4d706d34a040026585,0x368ff7a2a06a87e12d,0x2006f29c6a71e9cca7,0xa84ce04cd04cc1a9a0,0x762fe8dfa382972a5f,0x5767961340133ca76c,0x134c134813443f6436,0x543363563763b61350,0x529cd2474586135813,0x9e5a9db1e3b17f4d4d,0x361b9eba7eea6dadbd,0x412f8da289e5912d88,0x28b6bc562fab67a131,0x87e9dfdeefcb4f89ae,0xf589b27dc4c704d82e,0x5ba26d025d9480e417,0x5b0d8bda844c804bf2,0x6e6b37dd3d9b59dda9,0xc127497c4d92912dcd,0xee093a44d904c915fd,0x9409804aac4bc04d93,0xb09ae51b60b1795089,0x7031a8dd2526b35b3a,0x25f7d3e2658f7ef289,0xed8b9a6745d6a244db,0xce0c37fe3cf5b42d8e,0xf853f7dfda9a56927,0x137415eebf5626e088,0xc13788fbd9af75d3da,0x2d453ca1380f7bd137,0x390138c344e21e89c2,0xf13a0139c139813941,0x2758275027488a775e,0x7187c3ef13b4ba2760,0xf627482721089dc437,0xe504de17ba13bcfa3e,0x3e4fd759c4f004ea04,0xbf6bcbceefcaf9ad86,0xa7542791f09e2431f7,0x618fbc489d609cc0b0,0x2fc2791f6f63eac1f7,0x13cc13b0c6273826f8,0x313d05a27710ead51f,0xaf84ef21363f289ea7,0x7de244ed04e8058539,0x5a9af97ba8ffdbd07c,0x2aaf75f00f4735bef1,0xe224a227b02e35f87a,0xe73444dc217b7a289e,0xe4469144f83ea7189e,0x4fa04dc366a130813,0x289fa735a27e18c4fb,0x448ac06d3efb955a2,0xda7c]) (by decide+kernel)
def stopd8_20:=stops 40 [0x3dda00147bb40028ff,0xa0a3fc529597ed0510,0x3d450f793f20513ef9,0xed0317f21d17ed003a,0xfb4a05fb4505f85e8f,0xbd2dda000c7bc8005,0xed00503dda00507b80,0x4102dc00f796f20016,0x8fd681025f901ef2de,0xfa2904fa2905fa2687,0x41032fcc0c7f446065,0xb6814e5db40a73c7db,0x1e27d1f47f6817278f,0xb97eee23f9e1ef27e4,0x9016a5fb42b92fda15,0xd02a4af]
set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 316 1278 [0xc5f1f614f5be86244d,0x69e01b4afa988d449e,0xda57dcc8b9e963ec,0xc637cc28af6dfc1897,0x46fa5564a2b44d8ccc,0xabdc74e81ae91d040c,0x1b6f57657b1b58e3e8,0x65ed8daa659dee69e9,0x88ec7c9e8a7617a2cb,0x11a59acf755aeaf63a,0x4a59dc32cb37fdec6d,0x9157bb183c7dc2a32c,0xa4e65664e8df0297d8,0xcd2ccad1195e77c1a7,0xbd218d247c2a27a452,0xf513adac4f48c755ec,0x7c5a2432bd99af169c,0xbdabe6fde4ccd398d6,0xea7894b64bd8dd9b59,0x1b4658cea31b6648c9,0xfdf2b3d4ccb3f6d590,0x13064f58db6b37b57,0x9fb4b01b4651d99232,0x68aa4f75d5a491fb87,0x9dee8b1f45a1a8f8af,0xa0a0210077a3faef59,0x65cf1d144de551b265,0x7decb4352b30f45a2a,0x2d05010833f67597ba,0x610dd27b27bd4e246c,0xb0f86e8b75e161e02,0x9d00da5d44506e8098,0x868dfd2a07640c2b3e,0xfde8a88a48ac8a7456,0x47c9680e414fe2d329]) (by decide+kernel)
def stopd8_21:=stops 40 [0xeea3fbb98fe12720bf,0x4827df482fda04f97e,0xb8fed03ecbf4971fdf,0xbf943de4fc8944fbb,0xc556417e29b20bf112,0x20bf9037e5d8aac82e,0x803092d4c24517eef3,0x917661628bb246165d,0x9166039177c851764b,0xf1768b9177c8816603,0x9157ca5176fb9177c8,0xf95d902dcaec016e0b,0x4c97e577289f2bb3c4,0x7099005f84cba2fc90,0x264816e13200b]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 269 1326 [0xddc77eaab407209693,0x4a91bc38a3e3f8d5a4,0xa3b2ee9d37163e6b4d,0xbdd2d2d1d9640695a5,0xfae4769c4a169281e5,0xb5cd696a5838185356,0x9971bd6a294bd85692,0xb7b144645a6afa2d8b,0xe2477278ac99b2bb44,0x1c869aa8c4d907966,0x2795b19b2bb44b1185,0x132640390c60184216,0x2c2919a6a9413b80e4,0x4f042c262b63363b1,0xd59c48996030876526,0x6196d568f164026006,0xeedbeed7df7efd9a24,0x7f0516d296f7f7e8a9,0x672cbe9332d4d0c8d6,0x997cb50dcc96d26343,0x46cb272b3a5f3d33b5,0xa5fd0fc3fae8b6cb3a,0xf26878673386d312b3,0x4b22d917aa9a0d2c83,0x2f8bec1e3f92e8658a,0x2c1d6bd2966b3f9d1d,0xd7311acfeb43fb853b,0x738dd396ca19cc2cdb,0x1b277a30b37768cccb,0]) (by decide+kernel)
def stopd8_22:=stops 40 [0x4fa20992fd1fc264bf,0x85a97e132789f44132,0x984c97eef61325f84c,0xdf04c97eefa1325f84,0x60af099944fbe09927,0xc0163073802c60ef48,0xef4458c1de5881839,0x5183bdf163077963c6,0xe485183f8906d97e5a,0x7b920060f72400c1f,0x23077893982fc9103,0x17e38c15e487183bc9,0x8a307f84a982fc48c5,0x5183fc5243077886,0x7f8a2060f70028c1ee,0x8c1ea085183bdf0a30,0x25a3f827460ef00e]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 308 360 [0x6693f13b8ac8fe49b2,0xff5de9dc5363fb20ff,0x93a2b26c7f39281de1,0xac41d15984dc81d915,0x8ac82d1498ac60b3f8,0x9677ede9b9a2b20b49,0x4b0714dc7f3a74dc7f,0x62b3888acc09840aca,0xac15a815a4fa515a0e,0xd0d0db815b0e6b5115,0x6de0adc42b4569056,0x2b8868ae00ad40ade,0x8ae4221b882b581b8,0xecd062b99086e41bf7,0xe81d15d03456c03733,0x7f2457605752184e86,0xe875d5a3f076a7d83c,0x7600af06bc3245773,0x7a8af40fef66fd8af2,0xec415d4155815ec8,0xfe1a2bf02be8b5115f,0x57218b040b020b000a,0x610160c443b2057605,0xdb10ab861f0f116141,0x1d75648fe2c182c001,0xfc5840581057703b52,0x19c1ae29e0ac53b091,0xc102bd0f0aee522ac0,0x9ad847f16181614c62,0xd8b0e03d187e847f97,0x7efb7a0f7b9ff07307,0x587058811878a7a0bc,0x22f668b127da26ff4,0x8c589398b14073009f,0x137ec58b05fe921cc9,0x6845ec16b0569058c1,0x458d1e8a7c0b14e80e,0x63cfb05b015a816383,0x9e2b5829f82c39b111,0x117b1640c62b606eaf,0x147d2cd262a00ac39c,0x20ab25da6cd18b200b,0x4d3a2c894c592218b2,0xf4596c9d162c15e0c]) (by decide+kernel)
def stopd8_23:=stops 40 [0x5060bf8860af0c60bf,0x5a5b820060ef3140bf,0x443073800c60f7002,0xe7006281ee014183dc,0xa32fc1103073820060,0x3f4204c17e7463fa23,0x460cf4408c1de88f18,0xc93057a20c93077a20,0x307d881982fddfc7f0,0x3c60fb0a7305d8539e,0x11e3067823c60ef0b9,0xcc17e3ae60af4a11fc,0x20b53077982b92fcad,0x15e12608c1de94e3f8,0x418260ef7811fc2a4c,0x307784f982fde0c7f0,0x1f02]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 394 1345 [0x2c982ad0f4d2016097,0x2ca1f62bc83fa22b68,0xc22ca8f62b68f48ed2,0xca876116deb74f6a38,0x6603a2cb82cb068fe2,0x7d915b81fd5dd02f81,0x65096f7ab42cc9f69a,0x91670166c15a416681,0x287f4459e059d05952,0xabc322c682bd989df5,0xa402c1afc65c59f1e8,0x4456f05a03ec55d1e9,0xa2057c3d4a15fc1684,0xd3a7a54f197645a305,0x1690163c15f47856f3,0x1578fbb74f1440b70d,0x1688785a53d2a167c,0x805a70d1698169015c,0xb540b52227457f05a,0x89e8d0ac243bb8817c,0x5ac0a1efec8b56222b,0x45ae05ad05a30df468,0xb5e4b1644160015a84,0xc81690445b105b0298,0x8143dfd916ac16cc16,0x160c15ac16d49658b6,0xdc3c5b7004c05b611,0xfaa6c7f021007645b8,0x8b23fc3fece8b70323,0xb91f66a3aef485fff4,0x8b72322dc02c3d5c22,0x22dc83f8b7422af9ec,0xf002100716ec257bfb,0xb7c0b7a1d16e465116,0xbf095b34c3d157cec8,0x4629d7b15c81700945,0x421093e1829042cb3,0x151878b826229a2b98,0x68b862317087a1e0e1,0x8a8c3c9e283171015,0x2e20f43851171487bd,0x70130785b92194d26,0x8b8c0a9643dfd90210,0xb8a00980b843c2dc90,0xc640841ef529907878,0x287a28b920b901d171,0x14dfa2e5868ac42317,0x45cd0d17301fc5cb11,0x35a2e702e51f47f577,0x3fa22e802e782e594d,0x62e891f562e88aad26,0x69315901fd687d1ad2,0xbcb3a6e3faa756c2af,0x405d20dde8a9823cec,0x574f9e68ba60ff8c57,0x59007fc62b602ea11f,0x5d501c5d30]) (by decide+kernel)
def stopd8_24:=stops 40 [0x47f1c73057be0460cf,0xc14a307787d982fde1,0x83bc38c115e0a51833,0x490c1de20c15e2011,0x7821673077b60460ef,0xc1d6801183ad002307,0x460ef0466a60ef0468,0xe1c7f044ea60ef17d0,0x8be78b2c5dbc4962ed,0xc494b17e20b17c2925,0x58af0d12c5d897962e,0xc016487b802c90ff54,0xff445921fe592103d,0xf88485f08485fbe2c9,0xd217625e90bf125485,0xf0d1485d868a42fc4b,0xf1a90b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 382 1357 [0x8bae4a745d60a9a7cd,0xcd96f62ba0747f2a74,0xd875cd2afcecbc2775,0x2cb0717602a69f34ef,0x21949dd34cfad42ec9,0x116d016b0166464592,0xb05da05ce05c605bb1,0x5df05de05dd05dc05d,0x60a45d805d6118f87c,0x80945ad05662167202,0x473178416f0f569e17,0xc502b30ac33523d0bc,0x78c16d4c62d702cd02,0x1f85d425e6b45ba211,0x56625262f2045f2529,0x91286cd22f31cc5e50,0xbc166cfbd7a1780f62,0xb35e179c0130171c16,0x5e90a1b38bd022c83c,0xf80e40bd400984a4c,0xbb600e4524d6dd1768,0x11794178496e90bd60,0x16f4445b605b0059c2,0x8bb20bae0baa2d1720,0x80e42b1770a43e4c9,0xc16c43b08bcc0bc44a,0x905be05ea05e71116d,0x391087c5ec009e05c,0xface2f68683fd949ca,0xd3d74d2772c98bdc1d,0xc4c62f802f794c9752,0x425e6b45f32117c817,0x1a45f50977d7fea45f,0x8c5f705f629969eba4,0x5fa39add62fc82fc1,0xbec0bf6532e9bbc5ef,0x738c5fc24aa79bfc8,0xbee0bfa1a08bea0be,0x22f89779c62ff124d,0xd0bf2022f992450bf0,0x991a85fa298be85323,0x128c02731800a45ff2,0x211598a7997fb14301,0x91810a7ea5ef5a8603,0x60806070dc60606053,0x566291652fb3fdc584,0xd2388c12724f17fca4,0xdf182c1828affad5eb,0xc00528ff7e630614ca,0x4af4380c2331830278,0x230783070306908ace,0x614fdc60c01a51d6a,0x39467b318241804463,0x220c20422b412fdc10,0x84477be328a88c240c,0x6fcb8e901]) (by decide+kernel)
def stopd8_25:=stops 40 [0x7490bf2490bf5490af,0x1216e01217e903c4bf,0x5217e89217e90816e0,0xf093485fa40d52fc2d,0x7aa00b77c90bf49e0b,0x962ff2162f8f54816e,0x802c3427f8e2c57bc7,0x96203427b802c3427b,0x97e40684b7003425b,0x221205b802212dc011,0x63f9f11097e88884bf,0x58f72400b1fe4851,0x7961272fc916207b92,0x2fc2545163fc90e2c7,0x2c778868a2c7f84a96,0x28b1ee005163fd50a,0]
set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 315 1538 [0x82cbccbc18006040a9,0xba4c28e30a830a0309,0x5bf185c1858fbedeab,0x43e277e630c1f7079a,0xd19d7f11828f78c0a,0x864a5be040830808c6,0x1811e01a8184c18681,0x93357bd0c36010257c,0x7fde30304dfeba79a3,0xc611118c1c0388c165,0x187818746f8c3872c,0xc6fd7c1821e01a8185,0xc0771858266af7a187,0x8106201bfc82040830,0x60f1e07de30392d7c0,0x806a0615396630908c,0xdfde29dc617098abda,0x96fef5a791d77acee9,0x98c447c3108f528ecf,0xfea5ee7f7662828eb7,0xf751e1e39f16ea383c,0x746995be4bd5e958f9,0x8c4a631890188c7be6,0x6313831314c2ef6fd6,0x8c4637fefadbf18a0c,0xc523cf791898869365,0x4e0c541a31215fe718,0x14031295f9718c560c,0xa00368f6a02a003683,0xdf8adf18b0029c9602,0x18b8029c378ebe3168,0x20437c5bfafa3af5f,0x30062f35c325bf029c,0xfe13718c6237def5c6,0xf1858185818c818986,0x8d05a3178317831995,0x6170627063606350d1,0xc6e0c600c6057c6170,0xc530ebc3261778c500,0x31c1acd8adf8c6e0c6,0x31c86e33716ebbe936,0x8e8c631c9cc63829d6,0x31e06e3d62edf18ec1,0x7831f0f6be6c63d34c,0xc30c740c801a31f831,0x6318bc1904]) (by decide+kernel)
def stopd8_26:=stops 40 [0x3fd10a2c7f8a2c40f7,0xf787f00e8b1eaf8516,0xea0b17e58317c58317,0xcc8ff0400b1fe5a817,0xdc05e2dc016bc7b802,0x63dc06e2c7b007912,0x8858f7005831ec00b,0xee00b503dc0282c7b8,0x207b802cc8f70400b1,0xb0ca9fe588323dc116,0xcbf1951fd10ca97e88,0x4b17e88204b1fe89e4,0x4408b1fe88b1e3f420,0x3fd116646fa20458df,0x658bf7951fd106496,0xc29cb17614e58f1f62,0x2e4b1e3e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 371 1584 [0xbf0338b0c7615daf9b,0x3210dadaf1b7edec6d,0x645298c8802321862c,0x61d6315ed3a40a301c,0x748c8c2be9a60518f6,0x8f42c829e95b2bdbfd,0xc900c8e53028457e31,0xa0c980c960c940c920,0x509067ad6d2f90d0c9,0xc11193c19380404a60,0xbc21fa9d6afbb0c0b,0x32c1940a5bf579378,0x414afbaac0cb01f593,0x819618746e414dfcbe,0xdf8e15864e13edfa65,0x1a4dc7c66f8ca2534d,0x6523907a658c9e3d2e,0x180eafc7e865406530,0x6560ada5c65539a605,0x5180c2832c032b8f4,0x642063e08c2ac7e95e,0xd18d5eaf196457f34c,0x31a832d831f8329032,0xa028406187a4ec32e0,0x1422bc65d06410b1f,0x60065f065e15e08202,0xc66406630662066106,0xc86419eb5b4be4154,0x67066606651e578142,0xdd8605e089bccbabc6,0xd97c7e95ef5e2f637c,0x31f83340f017803103,0xe8dc7e8665065d15e,0x8cd2723348f0319103,0x83368336033583351c,0x3f2af19a406065831a,0x7697c7a95f76181960,0x546e3d406580c48a62,0x6fef6bfc8cd20c8a18,0x6f0d0466e25c3b0ccc,0xb199c19c037cd5fe46,0x6aff20c2b6ff76bfcc,0x3bc3dbfc76867121fc,0xde0d7fdf4e3b5f22ef,0xebef660d4af57c0af1,0x6dbf77d28bbdbf3bfd,0xb6fcdebbda4dc23388,0xeb85bf02bca46720df,0x58d8bcf6fe177b3bac,0x5bfe4dd7bff3c83ae0,0x3480da37f0fa79dbf3,0x7a934c0a02bcc49f4c,0x3bde875bbee8b082ef]) (by decide+kernel)
def stopd8_27:=stops 40 [0x8df0458f1be17258bb,0xcb08797cf2e3f963cc,0x647f2c5725f95b962f,0xea5a3f849842963ede,0x83e0fb79b1fc2a4b15,0x58bf21f1fde747f2c1,0xf81163fcb07397e13e,0x3fbe2cc8df7c08b1be,0x87a962fc3ecb17ef3e,0x17e5a53237c116946f,0x17e58d17680b176d8b,0x4291ec016523d8774b,0x8a3fe2ec42451cbb58,0xf50028eb0fd147145f,0x8fe0051cb50028eb0,0x213f8bb0428e5fbd]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 172 1570 [0xd605794f5dd16993c1,0xcfef4525b483ebdfcd,0x18ce637eb4105bf5b4,0x347a59834ad0fb7eb5,0x4ebbc1f6c2b798ce61,0xf3af65754bddedfd2b,0x4df10757a3b7e0408a,0x77abdbfa46741de0ef,0x85d3bde9be174741e9,0xaeb1b8bcf6fc0af15f,0x5b8383ca9f94ecb4d6,0xbc1d5f4bbcec38abe9,0x2a80af1def45c2a8eb,0x77b2775a7f583bcafc,0x2ef969eba41a466e29,0x770676067509ecb20c,0x33b07633c04fded146,0x9e4d46770675195a2e,0x28c67835671fb19e01,0x519e8245b7e3a8cf40,0x2e83c164]) (by decide+kernel)
def stopd8_28:=stops 40 [0x7d0848a2ecf5c424bb,0x7980109587d9210958,0x7d884ac20798010958,0x5dbe109587da210958,0x25917608424bb24212,0xc7d0afc5d9ebfe2ec4,0xb3f1e60167e3ec92cf,0xd12cfc7dacfc40f300,0x3f1764bf176f967e3e,0xb3177f8816603f1660,0x5b977f8f1768bf177f,0xe2eff4a2edf7e2eff0,0x5b801172fff322ec17,0x8b97e22e40b70022e,0xbf7c22e5f88b9e2fd1,0xaac2fc108b95e22f28,4]
set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 168 1659 [0xa3732d25bfd3b2478b,0xb16cee8b67f62cb6d9,0xb0e9e77edb93bb247a,0x536e1885daefbefe90,0x47f6862facf0c8c80a,0x628665b4b696d8666,0x3c18b19d3da40528cf,0x5285f69814a49a193,0xc3276d8629d2934366,0x4cf25674eed0630151,0x31df807209814a6d3a,0x205812f6ab4310aa66,0x58ebee6fc5a56bd6fd,0xfd28eb9335f7016022,0x1159d728160022d24d,0x9d74b9e02c002046ff,0x30a66c68683522bd46,0xdd859206472]) (by decide+kernel)
def stopd8_29:=stops 40 [0x3dc02c147f925828de,0x828df582881ee0160a,0x5560a37df2c146fa25,0x160a37c43560a37c2,0x5fac1440d700b051ae,0x7b9200b0f7d83faa14,0x9397e4961e37c92c20,0x3e39615e4964a37d60,0xae4802c37f60be4b61,0x4e6f925840d7240161,0x586792584466f92582,0x587b6c1f966c2f890e,0xe961ea496103d8900,0xc5f8678feb033cbf0,0x2dc100587fc4585fac,0x9e5b805819e7b801af,1]
set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 272 1691 [0x83ec85defa490ae545,0x11fb0b4f623baa6c0a,0xa6416164054077fb53,0x1dc93702a047aa7716,0x90a054005406f28150,0x85cc2fec80a80db985,0xb080e03df0a0381cd1,0x579c2ebab27efb864a,0x586337dd7e255683c9,0x6bed248cc0cb0c6686,0xad25ae92cad6d89233,0x2357ff4cc4a194cb64,0xf279cb6afdf70c957e,0x189cefb064ef8955a0,0x11eb09acc47ac26b31,0x26248c66b32a5662b3,0x589fbee193f01abffa,0xc5af0c970baeeecae1,0x45beeaad7eacedca97,0xb346064327b4313299,0x358df06d22c283165a,0xd15d493df409d0de6d,0x8052037c5b813a29b3,0xe981187de39be05805,0x6b37c0d2fe92f3dd38,0x46ce24281b27d27193,0xd809d28d8dbdc737b3,0x804e86f378d55a35a6,0x437e3939e71620606f,0x1d465d60274063]) (by decide+kernel)
def stopd8_30:=stops 40 [0x3dc044587b805818f7,0xb0f700b281ee0142c,0x96103dc02c647b820,0x97eb12b4bf584191ee,0x25617e8812c37d6040,0xbb103585f081ac2fc3,0x1ac2fc2e5617614eb0,0xcbe7a31fd61e646f8c,0x81545877a5a8feb043,0xa5615ea5e3f8fcac2f,0x797e4eeb0be5311fc2,0x581ce5fac09f2fd625,0xbf1c7585fbe04b0df,0x7aac2fc3ed617c1f6b,0x5f2c94c8df2bd585f8,0x20585db6585f8858]
set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 221 1673 [0x31c639bc805835f89b,0x499c81181dc46d11e8,0xfba9bc6f71c6940de3,0x8378da26a88d9e639b,0xb5f751b501b4cc71b4,0x7cc3508350834a86ed,0xc6962bfc8da03d2bb6,0x36b8f411b58c636a86,0xf964aefeea36c006c8,0x31b68046d90d8d2e57,0x576aeb90b3bebb185c,0xec0d9013634c0c8bae,0x2ed25e1b6c7ba5994a,0xe80f1568db82317692,0x4ed1b781798b836636,0xb7c1b7c078b46b45da,0xfa355983defeddab1,0x922a317cd1e2c1eaad,0xaa48fc56c324df0647,0x24de48d321a6fb4937,0x206c834d12d3dba3c3,0x778937d38e9edd1e1e,0x6f475f6922adc525ab,0x20a3701f75e9ad5bbc,0x846e106d9318daa0d9,0xb649f86ad05979b3ad,0x51b884636b15f23]) (by decide+kernel)
def stopd8_31:=stops 40 [0xeeac2fcc3c7f5868bb,0x7e4885235c900a46b8,0x1440f7240051ee4951,0x8af1c28bf1424e5f92,0x841451fc282bcaf1c2,0xb120028f624a851fc4,0xd17e4803a3d490a207,0x2fdd05795e39d15e39,0x25b8be1c1e2578e0f1,0x2510bf2418be2418bf,0xc7002bc7002fc58c7f,0xe3d8900dc7b800af2b,0x18f6240031ee4806,0x9000893dc900887b92,0xf70013a5b801632dc,0x900ac7b92040]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 248 1763 [0x70c9179edfe836640f,0x2a00ed2559359bec,0xd03d7d0fdc3279e02a,0xa91d22b51319f54f3d,0x474aa331a344e9562d,0xf63864c2493a658b8a,0xf7892329974a169d7,0xb36aa75ebc327edefc,0xa65b5d68a1d7bb0c9f,0x8990d8e192aab248c,0x222e8d91445d7ad5a3,0x92dbb48c4e17b45d0b,0xbe3b9ecb922491311b,0xd6f30e97ba85eb54a5,0x2e49b4bdbb127385c9,0x89a4df0b934b2b708a,0x6c530951057b54dff7,0x71be1727e7520378b6,0x203784c3d17b9446a3,0x6d5d8facbc30b92c95,0xe98d8e4e356b6dd8e2,0x6db738d7a63aa2aad9,0xdce8e5a2d49d8939d4,0x1f5273138d2e71d9aa,0x8e8a67aa3aadde88db,0x9fa8eeb78ad5cce3a1,0xeadde908a8dab53a69,0xe66d3ae5efa6d9]) (by decide+kernel)
def stopd8_32:=stops 40 [0x738e005b921c00f7,0x9000af3dc70029c90e,0xb800af29c9000af39c,0x81ee488563dc902207,0x921c40e71c40b72438,0xe73922015e7b8e2053,0xc44bb2015e53922015,0xf91b8e2bc918997648,0xc7662bc918a97ef4a3,0x78df241725d920a72e,0x578e3c578e3c5f9204,0x9395e3849cbf3c15e,0x49c2bcaf1270af2fc7,0xeb17e0849cbf7a71fc,0xf243ae5f9210f2fc49,0xc16a578e0b52fdea47,1]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 222 1256 [0xb02c088650286160b5,0xa86af43908373031,0xf78e440e2a0e180e0c,0x462705820ccdd557f9,0x8037802a037683730f,0x92038c1cdd7bee2391,0x4ed3238e038c839283,0x82c083930a056a3900,0x8323908373835d0393,0x341c1c1c1487ab500a,0x58207281baa1c581c,0x6f06ee06e706a80729,0x276872c072b072a00,0x1501c841c8401501c8,0xe8070e355a646e8350,0x7f430b827692c6ef06,0xe5a32465730cd8b062,0x49f50c2e09da0e5c0,0x3783978374831b82c2,0xa136f55ff7ca02a00,0x30c05406e92e8c500b,0x3980a050e5c11d4f3,0x978375035d839882c2,0x371576180a800de323,0xd40d520e660b0a0e64,0x8397802a039704750d,0x6eb1996375802a0397,0x1cd03b1cd41cd03b24,0xcc47360901503b1cd4,0x7380554ee91cdc1cd,0xe780e760bcc73a0739,0x3b0738216715958498,0x11cf01ce4271585247,0xc24c73a09671586aa2,0x3480da1248d784249d,0xd239e82c5276aa29dc,0xfc1cf4f873e29fbd22,0x1d00a791c]) (by decide+kernel)
def stopd8_33:=stops 40 [0x578e0d52fc2d42bcaf,0xf993e48524bf1c1aa,0xe38af1d50af7ab1fc9,0xb515ef5e3fbd68fe45,0x3f8e1072bc918b97e3,0x8e0852bc704297ef62,0xc12bc706097ef663f,0xc71ec97e18215e578e,0xdcaf1c66e5f8e3d92b,0x391c5799b85795e38c,0x6e57922612fded47f2,0x78e945f920528df1c1,0x888cbf9415e578e945,0xb2230af2bc711195e3,0x2347d92405d924008f,0x91a2ec90]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 101 1857 [0xb496f37b2f973afebf,0x576bdfd09a05626865,0xa81881daaed55581a9,0x57cc1f0fd56084f252,0x5e156af9c2ad5830ab,0x54ac34aa062c4806f3,0xa875e92a175f1c26d2,0xde6be3875cda4a89b,0x1c8a55c3ae6913508,0x7b6156039145d522dd,0x27455522f3da4e9e]) (by decide+kernel)
def stopd8_34:=stops 40 [0xe0af2bc7562bc8947f,0x38bf1791c5f881c5f8,0xa998e2fc717f97e5fa,0x15e487243bc9081c77,0xbc5e4715e39215e207,0xa38af1c91a578e7b72,0x78e4912bc717f95e5f,0x291ea39ee4af5331c5,0x227a45dfc2148f501f,0xc2f45ce916e28748bb,0x233f0b5339f85e9edf,0xe7e113d23e4cefe16a,0xd45cfe523d7e0a1d23,0x7c2d7e0a2ffe18dd23,0x5f0bf5351ffe102d40,0x1f089cbdf828bd0]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 264 1823 [0x7564ab5fed2472d085,0xb27e5aaab2472e0a9d,0xa7eafd59239784aeba,0x49a7ee64bc3a39296b,0x1502672a32a1d1ce,0x34abfb82ae91d241d2,0x3930dedd4d42037928,0x57daef55c7ee923980,0x883939f6bdd864c31a,0x604d2011a033437e39,0x8ded0f6b061453284f,0x4a39408accaccec046,0x5863e48e960e940e64,0xac74d074c0741073f2,0x1f7baf1f1d3cba3a70,0xd40ba4fd754c635f43,0xe65e0cd9f6b8ea22b1,0x733251ca4436e61a65,0x4527602a04b7ff76fc,0xa60e540ea47cced0e9,0xd5886763aa948ea80e,0x2d03a18ad30fd09a81,0x815aba47570be3a601,0x9cc74d2909bcbbb475,0xb47d280de04f8523ac,0x3ae83ae18b348eb60e,0x51e36f259e2ce23af0,0xc40883eebf11d74872,0xe3af96fc51dbf1676f,0x4088075e075f075c35,0xc8fc7174f1d841d802,0xe8ec4028c7601eb38b,0xec45bf11d8c1d84c5,0x932c9eec9abaa48ec6,0xb283b21f7dc327eda2,0x7682df8bc3b383b303,0]) (by decide+kernel)
def stopd8_35:=stops 40 [0x32e7e0a197bf089cb9,0xf0c6cb5173f85afc14,0x72f6a7c2f7e29a97b,0xbf0304bd085f85efc1,0xba5a88c9ee96a0be17,0x6725b88c9ed96e6767,0x1da45b99d99c96e232,0xa85b98e8ee23228b73,0x90852dc46441cb7119,0x821192dc464304b711,0x16e33600bf7bba45b,0x19b3c5f8cd902dc66c,0xa2fc66e517e33750af,0x144291ee005523df60,0x27c54aa46f8a3d48df,0x9d237c25455237f60a,0x43455237c509]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 164 1892 [0x82df88ed25bc7680b1,0xc2bb6fc4768076a076,0x76a09eebf11db01da,0xfc476e0b11db40476b,0xc0eda0ed80ed203576,0x1dbc7be815c2a48ed,0xaff95d51dc81dc41dc,0xee67d8f0c9c75e0441,0x3574c7740773315aa8,0x7753eabaa48ee8138,0x1f95afc77807770776,0xef452b71de4d40883,0x2ebab14906eb2c8ef6,0x593f7dc327efb16192,0x877c051df41df0575d,0x77f351df8c716e630e,0xd422d8c6150efa23c,0x8015d7479815083166,0xf067d831e081478107,0x23c30f2bf0f0a0f080,0x81e241e20fb1e1c07c,0x161248f020f002d1e2,0xf080f0603ba3c1108f,0]) (by decide+kernel)
def stopd8_36:=stops 40 [0xb801548df1463f48df,0x517c2885235c00aa46,0x1548f6542a91fdb0,0x8fe01d523d4510a47b,0x45f86a45f06a45f8a8,0xe2a348b700f7a5bc4a,0xdd48f61511dc00a896,0xe003523d8006a47b80,0x45b820148f7011291e,0x6088523dcaac772aba,0xa46f85cd22ec29e917,0x237df047f7bf1fc11e,0x1523ec894117e0a55,0x8bb046a91f68291768,0x51a52fc2549e4bf354,0x8284a97e12a90bf09]
set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 226 1932 [0x486214d5a436bb9a12,0xfb5c58649ad4a671ab,0xff5172dfcac3af0c92,0xa14267bf60f448d0d7,0xb925ab3c5133e80c89,0xfc4def520440060988,0xf4ee2e356c4df6f7ba,0x9b01107d67179ee996,0x608044058eb881103,0x36130110033a13c6ec,0x3dd7e26fc5c0608863,0x5cf6d9fb626f5bdb33,0x13b2e6c867a82dc9dc,0x7beb00ec7ddbfb6223,0xd2b2ead2c0c476dafd,0xb7b3c41c3928f187c2,0x3aaff61c20570cabf3,0xc8555e26513422f2cb,0x99f6eaad76c2caca4a,0x2eb030ea6c8d7db989,0xe8199c073145be80be,0xc07313dbeb35b607b6,0xb3b0768b3b068ed07c,0xc19f11c48ee4f36428,0x8b4656f9ddefaabe6f,0x8d22ca1f8]) (by decide+kernel)
def stopd8_37:=stops 40 [0x5f84aaa2fc25468cbf,0x5451fe29f0cbf30d14,0xbfa812a5f9868ff502,0xad62fc104a97e12ba8,0x7620628be103145f84,0xd145fa608a2ed2fc51,0x51332fc6944ccbf38,0x2f87e4517ea84ccbf1,0x8a28bf4c3145f8fc8a,0x7544f25f91693c976f,0xf144f240f700289e4f,0x17e45aa851fe45a90b,0x8a2fc8b456a3ec8b55,0xe4ee28be277145fa4a,0xcbf1a53df2edf1c517,0xd28a3fc695217ea8f7,0x4c5145faa1a52fd50]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 227 1270 [0x6a11249127c3f1af9b,0x351cfd5ab127bd0c0,0xf7f538c07139bc31c0,0xf748f446b9713b8b36,0xf59dbd8bbd3bfc3d18,0xf05ec5ec58825f7d30,0x47a411178c3a4ed6f5,0x93b1514fa87a00d93b,0x62bd0e22935f247a51,0x4f02c4863d30f0a8f1,0x5884831e9ce62e48b,0x527e25f01a8849469e,0x510f0610768b3b45ec,0x1c41e9ce63d308c203,0x7a8012618a083dee50,0x4145a2f62cacf04584,0x67cbe501c4045ad1ea,0xd045bc8fd163d410e1,0x74fe62fdf9d3c5160e,0x28bcffa917ef4fe7ed,0xfd162e9d6b79ad07a2,0xe18f5253c5156f3da2,0x38b04517eeb79ad17c,0x3f4a03880f39fc1e2a,0x28e2c9151d9e2cbef5,0x1620f540]) (by decide+kernel)
def stopd8_38:=stops 40 [0xee0069451eef9228bf,0xc8bc69451f634a2881,0xf10510d147f886a42f,0x97e21aa8bf10d5428f,0xfb145fbe58a2fc5263,0x2fdf34517e1f628be0,0x1028bf5463e5fbe78a,0xc517624a28bf1028be,0xf10548578688a2ec4b,0x3dc00a487b801490f,0x51ee20a0051fe2921,0xe897e20a2881ee20a0,0x758a2f9f0828a3fc53,0x95efaa28b77d3145f8,0xa33dc00a1a33fd50d1,0x8a2fc5101a33dc00a1,0xa0f13fdd2a147fa9b,0x150a3fd5]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 317 1962 [0x7e8b8608b4a39df9eb,0x61151d1045ed02c420,0xe2630184477be39f1,0xbac07005886bf1a6f8,0xc001c47be26e038088,0xd567403800388f4501,0x48a0381f53cc9ec6b8,0x91def8e3818d371716,0x1de24df1dee9d78cdf,0x5c95be22fd8b0e3add,0xb8c07031d9e88bc744,0x17b01c4e68c3ac1f08,0x60d08d4d7d2e7f9d9a,0xafc68dc284027d27f3,0x5f95fb07c24bce1621,0x47849123771dda9aa4,0x3b149f858a68c7a76b,0x2c3a78ba5e151e2c91,0xfb4f074f30394fa4ec,0x196963270bf5177337,0x880811bef10b9bfa4e,0x2e0da6216366ed4d21,0xc4df69e9e449eb98ee,0xb37370eec06886aa94,0xa7a79183238be311b1,0xa1cc429a1de0d4d219,0xd43988d475bd785c06,0xe29203510645ebb180,0x8fc725696370a6f8f9,0xc2eb44521677d8e092,0x9766510bb99be8e58d,0x9d8f06af9bc686214d,0x357cda3cb1b188db32,0xa7c27603504b1accab,0x71113bf314a5e08b,0xd7466fe88070]) (by decide+kernel)
def stopd8_39:=stops 40 [0x3fd50a207b805428f7,0x3fd50a0d53fc2d550a,0x51fea85783fc24d50a,0xea6ea8bfc8a8bf7ca8,0x545faa7d92fdf5d517,0x7ea83c4bf74a8bf7db,0x7ea8816e01516e0151,0xc2d5517ea8f17e8951,0xa8bf085545faa0d52f,0xfd506097eabc17e126,0xbc12a2bd54a2fdf2a2,0x43b25fbee8a2fd5562,0x7f33d145f807428f51,0x5062fe30ff18517fd0,0xb1fe0800a3fe20a2fc,42]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 418 1764 [0xc90d0a1f4c01c40491,0x8855503480fa83cf47,0x92203803ea803803e,0x7d6052aaae8f941a14,0xa8fcd68a3eb90eb9fc,0x6ef51145e73feb4798,0xec83ec1ca34c2ce8d2,0xfba34fdc12ffdf9d23,0xf8f3cc7da3ee0c38e9,0x46901c401c06603510,0xd393f7af37cd2a1f6c,0x43ee00380038803500,0xa73f5fd4f35a77d3d7,0x879ef2036888fbc0fb,0x1f8001c41f7ce4101a,0x6a01a817f7af57cd1a,0x98eea7aa87e1007100,0xc60fc472080e00fb40,0xf303f283f20038888f,0xbbc80da22035003803,0xd2fecd7cd0a0406a1e,0x47e807e71e031db4f4,0xfa4e79d95f3daecf14,0xd6731fa8791845fa91,0x29fb8bcb2f7280e20f,0xf9e7eba5e1fb4f87ec,0x3280e242f75832f5bc,0x101e7f53cffb9fdd9f,0x5477b74bfcfa7e9407,0x1c001c48788bf75bcc,0x8038075d3d15f73c50,0x8fde4bcd68fdc3c038,0x7b01c4e6f230fc2fd4,0xa5e65e0d584e9156bd,0xf941f74e45386a938e,0xfc01fbc471fa41f9c1,0xc63f303ef0f734691,0xe18fe26d160ed471fa,0x433687f407f307f211,0xc0fea0fe20b1f681f4,0x89b61a38fee00d20fe,0xf409129f80ca3e8a04,0x40fa045004890e3cff,0x481f301efc1ef0c703,0x4500d61f6b9168761f,0x28c71e347b0ec06800,0xc3fc948ff001a07d02,0xa01140ff80ff60ff47,0x9e7aca280d016fe835,0x98ff408a2458a9a566,0xb781e06618e3ff03fe,0x81982d8a4000a8ffe6,0x91f7078caa03a4c767,0xe0748066054564d5f4,0x7b36997af1d9e06198,0xffa0b2f1fe83de030c,0xdc80107ae07dd1e6f8,0xe401006982e6fe8b24,0x90080b90060f8637e7,0x631f781ff815e]) (by decide+kernel)
def stopd8_40:=stops 40 [0x147b80e85b8015d0f7,0xe0370a3dc0462dc046,0xf70045228f7002831e,0x8a3dc00ad47b80a828,0x1051ee005783dc0042,0x5028f70028224f701,0xee0800a3dc00aa07b8,0x8f7002991ee1760051,0x86a3dea0a207b80155,0x443c1ee10a2881ee28,0x85d8a207b821440f71,0x8fe288563dc510647b,0x2ed4e47f539145fbef,0xc228bf146265d9888a,0x6fbf18a2fcc54517ef,0xb145f0648a2fd10214,0x2e4517614e28bb27]
set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 340 2053 [0x8b035c163ad9238e77,0x917aa8d81b1fe81227,0x8fb7f41af00910dee7,0x8e04885ace4d221e01,0x2ac46c737f408a11fb,0x50b4d2cb4d6ce6d22d,0xb3d1638360134b3c04,0x4a6fa04518e45edeec,0xfa0d880450e73c4b6c,0xce9d2aa12b12a0f042,0xc87a2c06931dce3d65,0x6281c303a40330c706,0x3c0cc16cad89c6c9e7,0xcc73679fba8310b63b,0x41e21f40cc01b43506,0xb01a4061963a5b3b3,0x272205a82cbec3725b,0x60fd1640c59030fe8b,0x3d726d9e061805a1b,0xb11b19b63c5b50b1a5,0x406180dc0f42b4fb63,0xc75d67b4b5078a3cf4,0xe3c6b3b1dc89bfaf43,0xba2c737971b544ad8d,0xb1dd8aad58aa8f6360,0xfd81b923591799af96,0xc27a42c8dc3c60be5b,0xfafe6f54557a451034,0x3b71cbb1bb13d2d76a,0x66be77366e083b4172,0xf20220e886a99645e,0xb57d7f368ab74890b,0x3adaffd8f98a4ceb17,0x6a217bf6f63e68922a,0x487f2d01a8f89c7cc0,0x7f63a7816a7c4e302d,0xf7ee5551245f5928f1,0x4db22ceb9df5ceea8a,0xcfdae77034c161e48f,0xfb7a77f893a7ba75bc,0x816853e659e151e2c9,0x11d605a14f976e62e2]) (by decide+kernel)
def stopd8_41:=stops 40 [0xc7f147991be30628bf,0x17c6423f9908a2fd4e,0x421e5f0a10f2fd4f45,0x1fcedc517e3ae28bf1,0x5f8a48a2fdf947f3b7,0xf993e4e2289f26714,0xfa82ab1de0aa0a3bc5,0x6a7e3fa9f8a2fdf9c7,0x1fcab4517e45e2bc1f,0x7d9918a2fced47f2ad,0xa2fc10ad4778498ad4,0x28cfcbe317145fbf48,0x45f8a2bf2fc9a4517e,0x2a4515e15228bf5311,0x8bf52f145f8a5412bc,0x8ac517e4d62]
set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 165 2006 [0x174bc2e38b84915ec5,0x638b3bbdf6b1648e77,0xb7b3f8b7b3fbd4906e,0xa136953fad16b45e38,0x30641c1ad6c3a758fd,0x860e9e40f1b61ad07c,0x86ac37bfa41c1ae1ad,0x17f239dc5fc8f145fd,0xe1fbfd4618a8f3478b,0x7cfbee3878f30a3d3,0x7e22c3f88391120c82,0x210920cc2080dbf63a,0x20e44483a01e8ed148,0xd68b051cee2feddab,0xaf9f34783048220187,0xf0f53ad1e2c83a05d3,0xa79dd1e2c83a05aa13,0x1cee05a041180922ad,0x29e0d2f73f9]) (by decide+kernel)
def stopd8_42:=stops 40 [0xb1fcd04517ea8628be,0xe5faa28fea8a28bf7e,0x984517efda28bf14a8,0xcbf7ef145f9658a2fc,0x8e28bf7c0851be2839,0x5f87a8a2fd524517c3,0xab85f0a94c8df2bd14,0xa345da0145db6145f8,0x17e2952cbf30f145f8,0x4d145f87b8a2f87745,0x5fd47f7f31fdfc47f5,0xb8f5043b25f801d92d,0xa2293c403a0c7a8075,0x1d0449ea0223a3d403,0xa807540f500a1d1ea0,0x2ec03a3d4100747]
set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 237 2030 [0xe8e3fc0408093f61ed,0x1fe01c0049871fea28,0xded6ed271c593f7d47,0x64a3f1f1d5149c71f1,0xc3271c8d37164e3ad8,0x6992fd07947d94a6a3,0x9d78cdf91e1e2f51e0,0x3ae4add1de24df1dee,0xb0eb8af78e2adc5e3a,0x15690687d905810020,0x8ba5e151e2c82d113b,0xa0e9e7b7fb2ac2c3a7,0x55a3f5120d420b837f,0xc145d3e12497be7b9,0x6922ad20d8fb20c020,0xb00ff19a3dab51d277,0x8fe24320f420f0c483,0xe3b483e293a41f1b4e,0x2c0cf20ec20fcd59,0x108235b44200f62060,0x84221a8fe410861084,0x5941e6841e841e0422,0x1c41908e108c0fea3,0x68e8118109062cc7f6,0x14c84907f7350f386b,0x81fc8da42604258425,0x684248d5d530f3c211,0x6d55530f40da427042,0x242804278423841f17,0x905da3cbd41e88ebd7,0x49085200601990a210,0x532150214cd48]) (by decide+kernel)
def stopd8_43:=stops 40 [0x1fc03aac7a8074c8f5,0x578233d2bdfe47f7f7,0x7f7fd1fdfec7f33dac,0xf8804e8ff8011fdffc,0x4cb2fc13a347d88745,0xf88041e27fbac85f82,0x9d8ff903c4bf101e25,0x17e72218bf0c71e5f8,0x860bf2fc28c317e1af,0xbf0dd0bf783fbc0c5f,0xee0317e18274bf8418,0x2fc36a2fea062fdc0f,0xf820c5f86f05f84286,0xd58bf0cc8bf0bb0c5,0x524bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 364 2133 [0xbd30e5da0eee9edbb2,0x72ab30414783041c3d,0x996cfe1e91761a4163,0xa6ed0df41e6eacb40a,0x68666bbb7017c07693,0xe770f4ce79fe79d20,0x1c1e2814473bab2563,0x3c59eb40961e0288fb,0xfe8202c0f70405836d,0x601c9e94b933c0c601,0x729bb5d28673d4c0c,0x4d07c007be07ba2bc1,0x465c8c663a6452c956,0x7aec602c04b2d42f4e,0xf847224e73db79aaf,0xa9256a604700f8d6ea,0x95b1d53e79776b2319,0x319ab4b7d443511544,0x3d25794b01ae33c08e,0x9aa5dd2e06b8f011c1,0x5e81ae0204718dee9d,0x781221532ef5302381,0x3fd5b37b9e31603286,0x1947d2452313d2475e,0x5ac62c2f14d07c4638,0xa283e30de061351b0c,0x7e3bceb78be3afe968,0x3b8c42c6ac72c2e4eb,0xb0348fa048117507c8,0x7d24de06133d164c8e,0xa61ea2da0f943781a4,0xa438058080903d597e,0x6f763e989e2563781,0x68c09005632a1fa048,0x2151d1fa04814fc6f6,0xdce05efb5ce72ddaf7,0x4c0b229812c00b0620,0x52598d9359ce752d2c,0x1381c07d2495953b61,0x381f301ef13dd139cf,0x67e24059124560541f,0x739e038027fae01602,0xd4bc4f6fc49cec6dee,0x700d64ad41f4092c96,0xcd0fa415e59ed89dce,0xfa0]) (by decide+kernel)
def stopd8_44:=stops 40 [0x4a857aa78fe003e4bf,0x8fe003b4bf002fe5fc,0x97eaa23fc4d4579c9,0xfe7763f8027d2fc00c,0x8578b78fe15a3f89c8,0x1fc79c7f88c8af0bb8,0x4cff0e11fc21c7f553,0x8005f880400ff04003,0x43fc05c2fc100b87f8,0x400fb6c0801fa0802,0x2fc01a2ec100347da0,0x4bf002625fae1fc12e,0x5f80c85f9de8fe007d,0x800eb2fc7047f001ba,0x1ee5f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 416 2220 [0x606d8f7d267cbfb671,0x76d30230033df6b326,0x5e3b545a5b3c53d8dc,0x9ed5563496a7b7d236,0x5c9060b367ed3a0665,0x40da085d9928f05258,0x52769b3052d85c966b,0xcbf408b1e8b8bd87d4,0xd81ac0116438e57c54,0xfacc4e90a293b3474a,0xa61169177b01ac71d0,0x507dc63ab0270a4be2,0x1d581382b33563f5d6,0x5fddfa04e0abbe2a4b,0xef23af8a995581242b,0x7f49549ebfbbf40921,0x80cb1906b84554df29,0xbaa232cb1520548042,0x9f01e8713ef2943f22,0xbc1be197af33b33953,0x3f117d98dbe01e8cff,0x37ed4aca683f303ef0,0x3d1ef5a8ad3f555f5,0x99e901e866f73cfe24,0xe594f38b4f63e2b5b3,0xb187e8132b7bca592c,0xb627fe5fde254bfe0c,0x8a997f491fc532a9e6,0xcbabe46e86b1e8efa7,0x736245c809b00811bf,0xcd683f50cce6216256,0xdb73b656e95796e3b2,0x20ccde83f614c4acee,0xcc04e83827dfaf3a90,0x18cc1fb8c627679601,0x60398f7070867f5d49,0x89162a60399b417b60,0x8601c309cd7bc93021,0xe083718ad8cd80ab00,0x26231990cb7f73ba0f,0x27fa043052ece71a4e,0xab16c1c400860d02ac,0xa32b3fa343f903f000,0xe0558b7021836ea13a,0xacb75767f629649a4,0xd85c9661585c95afad,0xa1dd91267aee83fa1c,0xe93f520448b6df7806,0x590bcb0b92b2cb485f,0xf5bda5a3b4dac6d203,0xad3f2365e2df8ab5be,0x1cf1569bd4d]) (by decide+kernel)
def stopd8_45:=stops 40 [0x62dc00b4ee3d45847f,0xdc80dc7b808032df70,0x701b84ecf73b9005b9,0xc8f7040371ee004ecb,0x10c7b800c71e7b80dc,0xc0063dc006bc7b8039,0x1e063dc0060bf3dc28,0x8f7001ba1ee01e16e0,0xc13a7bc2005bc2001,0x3dc0382dc0380c7b80,0xa18f7001b51ee02a06,0xc1125b800de0f70010,0xc7b820018f75018b70,0x563dc006647b85d800,0x808072dc040296e003,0x996e76200b7010125b,0x1492dc1002293dc01d,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 626 2217 [0xf6996c9d29683fb08d,0x7debf12388d40c035e,0x8011cc11ca11c811c6,0xe815ed2d038c11ce01,0x8e475047482f5c7d48,0x8e0e40473805104711,0x1d622f11d01bfa0511,0x59e91ce638144038a1,0x6008ed1e91d81b075,0x48e83923bc23b82764,0x3c0072423b0364748f,0x83891e42d107c23c42,0x62f723b4d48f31e93,0x8080b0012c6da6f00b,0xc7d0405800961ee0e9,0x7818c03824c03a8012,0x691ec3d23d49723d06,0x7c047b8f0208380630,0x47d047c92a57247a04,0xa60ea80e5047e047d8,0x2bf09a109810941080,0x318391fa69b21f4cd5,0x3fc23f8465c8f808f7,0x18ebd99a92e8d07582,0x6120412021a02c0480,0x12083de5a8eabde920,0x4908090731920c120a,0x42701d71e242824244,0x40d7008e0d242c6628,0x80907254ae48f41e0,0xc90f090e090d090c09,0xd4c08e01d839c1cb25,0xd493525549f5ccd4bb,0xc91119f8922021d4cb,0x1e92242bc8f4041125,0x5424507808e3458913,0x38073097245c245824,0x6024a9a1a95eb98a02,0x57203c820c12f4f124,0x48d8f491a091915f2a,0xd1ea72e04719ec48e0,0x3923e33c091091e091,0x924212403c47a84bd6,0x91c66ded0328024437,0x91849104860891f263,0x203b2039a143449084,0xad24508506391c6012,0x7d04721b6492849219,0x849104868484847f04,0xa91e842908e40de491,0x2274493849318ebc91,0xcbd08426af12521250,0x125433892152756115,0x8cf563925812560110,0x84729b649784970496,0x9804870485047f847d,0x448d42150472849884,0xbc8e63681a40120126,0x143449084878891f81,0xed1a839c12621260,0xd0548b421584730048,0x126862499847d32d4,0xdef126e126c126a00b,0x32db1c921093809120,0x3c093b093a09390090,0xa04800e79a9bc93d09,0x2533f526d2221106ff,0x93f36fe81206249f05,0x912464366f664a008c,0x90325b6f1ca1a25047,0x59e4a184a106fe9bc0,0xd67824200b0620ed9f,0x128e128c128a12887,0xb1eda602c189292129,0x5002c1882cfdb07707,0x31064a684a604a584a,0x82202466b4c94e0058,0x4318392a0129e00f20,0x939093209260924091,0xcc2544656842c01dd0,0x44089d124a6d049402,0x216120211fa3c4a900,0x41254124e124a122a1,0x3bc03a201661276127,0x85a0846124a12a46d8,0xec5489526560f5cad0,0xa9892a812a663b11d4,0x186070005904ab04a,0x90958095728dae48f5,0x912095c095b095a095,0x247424586490209190,0x42093c092b1e92501b,0xf7d02c8077cd41d209,0x84b004af84af04ae8,0x85e085c084851544b,0xd892c413e2b4875835,0x392ca12c800b012c63,0x212d012aa12ce12cc1,0x684b61a92d612d412d,0xe212e012de624b704b,0x64e4ba1892e612e412,0x5421804a1849e9cbdb,0x12ec12ea00d612a248,0xe692f412f212f012ee,0x1e01e9b2478245cc64,0xcf1678833495604310,0xc097b08da075076c9e,0x82328127e30c97d097,0x7c36f0daec0600125f,0x7d06b59e30c97e09]) (by decide+kernel)
def stopd8_46:=stops 40 [0xf2dc013396a003e4b7,0x7ccb7271005b8054,0x70150224e70112a1ce,0x639c100a873820150f,0xed2dc00bf96e02a5,0x16e00e4cb7006465a8,0x44d4738cf802dcb040,0xdc00fc96e0806a39c0,0x544b7004d25a8033f2,0x1000853dc015f96e01,0xcb5004fa5b801812dc,0x15802dc01dd96e009a,0xc0445293dc100f07b9,0x78f7010165b89c802d,0x15a5b808815a7b8089,0x222aa9ef01a00b700,0x16f2dc02aa96e]
set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 265 2431 [0xbe933fb036c2864cf1,0x21a6dc5992c95ab3c4,0x98118119ee0fb9f518,0x66712fb4e981f063b6,0x7e0faf432e4eb3762,0xbb204283b97dbb3343,0xa1c0b33c5fd99874de,0x8162864cf1fa0cb59e,0xfa195aab567897d2fb,0xf6325acb676c4b3dc1,0xb4f12332cb35b2b683,0xda0fe9761899907f0d,0x59edb3c59e20eec912,0x3bb78b36792d95741c,0x30accf107b77606041,0x6d02de933c5ea3c58,0x5b525b681678bd67f6,0x7410c013b8b3061da2,0xa0551f6ec0c0bdbb66,0x7a2090af3b880982de,0x9ee843215e74200392,0xbf274d27ace2f496da,0xd2e42021e3420109ec,0x203008b09e81181dc4,0x886613efd44e7a5ff4,0x8901162a34f4dfed46,0x753489d99232dbfa4f,0x4de75272375227e5c7,0xd3621a010204f89d23,3]) (by decide+kernel)
def stopd8_47:=stops 40 [0xb85d808873820110f7,0x796e0223239c044647,0x20b005b808112dc040,0x12f00016e4160097,0x140d79ee0022591cf0,0x7b808132dc79c016e0,0x80ad3dd4502dc028e8,0x5532dc0282e33dc02,0xee014563dc100507b8,0x3dc004396e0021e81,0xa07b802a32dc0151d,0x1005b87080a07b9298,0xc056a07b820140f70e,0x6e201003dc1000d33d,0x170b70402e1ee2001,0x2d5b02007a820090f7,0x1003cc1001f73ddb00,0x80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 510 517 [0xe93af3477126903792,0xe6934c134a1dd49971,0xacd5134e33cea4d084,0x63299c482715ec9bce,0x24d484141acb93503d,0xec9109413543374c93,0x64d604d5821a84a784,0x9610520e343d209c3,0xc464d70f7dc49ad259,0xc91360324eddd3326b,0x4d904d8821b04a804e,0x6837944c204d984260,0x26a4d80c9360136a13,0x46a88d9e639bfba92a,0x2d2828c021c18fa92a,0xeb38b24db84db03340,0x494d4de890281b602b,0x46691110e4d5926e02,0x87412a6137413721bd,0x6f426f0349bb0dfa88,0x21d84aa06f526f8272,0xaa1bd4de752726fc3a,0xbb6888781382138012,0x270c2708349bb0d27f,0x21e84ab06f526f827,0xe304e284dc04e204e2,0xb6d16a33586938e6a4,0xb416a014641108c786,0x2728272427201b4c19,0x6d3066c09cc09cb1e,0xc139a13705d5b6884d,0xa939e1388639388139,0xe8b37b3893a01a2209,0x9d104433527349c51,0x44135349cf09c609d2,0x90444066b09d409d30,0x13aa3dc93c325de85a,0x6888a0cd813ae13ac,0xa213820ac7a36a02d5,0x73436efdc49d809d78,0x276827640c70d49cd2,0x39a6fd16ac11181880,0x2239a93b813b6139c1,0x13be1393bc5db24ee8,0x81b206c6962bfc93c0,0x278c616812788c64f0,0x9c92bc11e07bc961a,0x22702260303030184f,0xe509e425213c362d68,0x809e71e0420e09e609,0x98d098609ea09e909e,0x2b613da13d867c9eb0,0x22584f81c93de13dc1,0xbc9e93dc13e2322d68,0x134257c2574cf91e27,0xc17c016b8113c11201,0x274036a830315f180,0x3e4325442803d783d6,0xf409f309a41ecf8389,0x9d909c0095c09f509,0xc3d27d81ca06e28722,0x4e819147427bcf78b5,0x724b01ef27e0649f70,0xfd84fd0b4d88a013f2,0x4ff04fe8ff93f8024,0xb025847a4ff8ce24ff,0xefe49da1ff2704fb20,0x1e28087a5009765001,0x449f906060603087e5,0xbe502850215f280c47,0xa4791ccbd15ca8a061,0x413ca13c813c412c46,0x78c88a2140613f613f,0x8242820db36503842d,0xc28342830282c28282,0x283c2838bb2638261,0x13c25c11576ba99284,0x4220cdc322249884fe,0xdb464c284169a8dac1,0x4107276eca120164bf,0xb19761089f5ebad7d1,0x8a41408724f404f384,0x41414125dedcd8b600,0x5d3dc942a142814261,0xbaf5db5f4c]) (by decide+kernel)
def stopd8_48:=stops 40 [0x2cc1003479820068f7,0x2e3dc1000ad3dc01a,0xe7040191ee01716e08,0x25b85d8200738200c8,0x1de96e007d4b70026,0x91ee03216e032323dc,0x1c12dc006e96e00375,0xb800eb2dc056647380,0x4816e00584b7001ee5,0x7271205b900f92dc52,0x40e7055081ee407ccb,0xbf902dea10ac7382a8,0x16e58240b70ed205b8,0xe4816e0886a39c67c8,0xf72057e5b9033f2dc7,0x816e30240b70410a40,0x115902dc9f4]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 270 2582 [0xecdc80be38b5f6ec81,0x9d04245dfd017c206e,0x6208a612b72b6cbac5,0xd2a359805f00730d8b,0x12d699e0c21319d377,0x2f9f6980e63d950c,0x8030089fb30b17210a,0xd2743498aef4c6e045,0x8156010c18545fac6b,0xa021808542735ecbe1,0x4540bd90598d9d58b7,0x4db7f74dc672a85b20,0x9ce34dffb72664341a,0x25139d02ac02182316,0x608aa0894177410b04,0xeb9d4f9d6975d9d0b6,0xfdd79676d51cf622eb,0xb567ea5b35b73ab24c,0x42de9338b99fa46d95,0xd50b2fa8cc4157d977,0x5cd5134b9a2fab5965,0x1582d2806d02183508,0xe01a82de9d0d118901,0x811200da3a942ded7d,0x71fbab1806d1120ebe,0x83afb0864164f59a36,0x51a22b85b51715ab98,0xad50cc913403584fdd,0xd16975f64b2a99a8b1,0x28b2a5fdeb99c67d8d,0x47421a2858dd36fb7f,0xc83bac4efdd08b0169,0xb6cb7606db0c1da8dc,0xcb2cdfeadac93817ee,0x51e0820eed12db0c4c,0x176ed982745b30]) (by decide+kernel)
def stopd8_49:=stops 40 [0xb820d3207b8221e0f7,0x85c3dc4102dc402207,0xf7049081ee42e16e08,0x47ba00440f3043ee40,0x40d1660881a3cc1103,0x738220c8e7044191ee,0x40b7131205b85d8220,0x7c840b7c84191ee3ea,0x1ce1ba40b70dd20c8f,0xdc816e1d640b721599,0x8191fe05c7f8151fc3,0xfcaa47f81b1fd2dc7f,0x8bf8211fe07c7f81d1,0xcbfc998bfcc68bb119,0x4da6f93684097e8a08,0x1924da5fa204]
set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 237 2611 [0x3d55fe4aed929650c1,0x81c037be50483660df,0x6445c18c4091b11781,0xc116c1174f780f45d2,0xc0e57e517c416d4117,0x80344d51942769b050,0xc4ed1916d4bb83d00a,0x332826c4600b9c6cfb,0x392a53c5772f26f035,0x777405f013a8b84c30,0x5b6046104cc696ef6f,0x6dd8375e017cbb3774,0x69405f007321dd8277,0x17c370c5b7046200ca,0x608a86080e63301300,0xe8646d4d0e5964cc39,0x8036804488dd164616,0x5f7806a21a23128231,0xbbacd1c33300da0bbb,0x97afafb33e50199330,0xb241e2aff05d2ff771,0x60368a9dfc2ad5ffef,0x4785d4b88a0369f635,0x9fbec9078acb22e4b3,0x122d20e308b4e28e75,0xef155ea55e2ad38e2f,0x51779dd349d05ee994,0xf11ba5995157471a]) (by decide+kernel)
def stopd8_50:=stops 40 [0x12fc204f17a885d4bf,0x4bf4408204df34308,0x94bf08132f2fc3242,0x4654bf8270812fc206,0x53acbf4e90812fc20,0x2fc5d47f1750812fc2,0x4204bf081d45fd4081,0xd081ac5f820812fc21,0xe4bf442925fa20478d,0x3d102a86fc148fe883,0x7f2fc326a15e881543,0xe8867c9f441da5fa21,0x4ea2bd102d467c158f,0x9210a5fa20410a6f86,0x649a197e8811a19be1,0xc3fd1082fd108047f8,0x448011f68ae17e8815]
set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 279 1649 [0x14948612fef73b3c51,0x48a438ab44eeae2522,0x5148622c9dd5c186a9,0x9186693be2ae522902,0xbc5180e8a481e291c2,0x882b89494149252bf9,0x2306c1fa2e18b47694,0x5dedfa3aef4ee52385,0x4b11970f806a9292c9,0x26d17bae2ca4c1ea4a,0xa4b354ba56df894925,0x578a4d2994be8f3949,0x856927baef2b01a8c5,0x1ed4da97ebff9c101a,0xd8652714ebe7fdc06a,0xcee0c3fa528052788f,0xf14a414a22b4a2cfd2,0xa81dc5948a40345298,0x552bebf9b455f5de94,0xd56ae5271aef4a560a,0x5d58a52285cd40150d,0x2c852c0cca573e83b5,0x52d1f6eca5821fdda5,0xbfb7652c90debb54ee,0x5c0a5b3694a07da557,0x66eca5036b3b4a5d0a,0xcdda252f1b6eab2970,0xdff828c3f6dd8652e8,0x30052f86dfda15582a,0x7f29ffa7fa998f8fe5,0x4829448f9b17fd8b8a,0xf8fe37bafcde67ef29,0x31ff9952ebde5c53d9,0x6c5675c7f0457ee8db,0x50a52f8ff8fff65298,0x8bcad6eea2fd]) (by decide+kernel)
def stopd8_51:=stops 40 [0xa66fa2345da20468fb,0x15c37d108046fa2041,0x4087dcdf440921be88,0x6d102346fa24008db4,0xf72fd107597e8811a3,0xe88f14bf442ca5fa20,0xe297e2ca3f8b286497,0x27297e19305a5f8649,0x614e2065da24e72fd1,0x8df1f13c5f85c88197,0x11fc40c7c4bf042067,0x821032fc40e0bcbf1f,0x2ec29c9ecbb103ac5f,0xcf1bf06278bf0b927b,0x3065d9f0853976089e,0x7991b60829cf1b614e,0xbb0a72ec105397614e,0x14ec8bb0]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 270 2656 [0x4c3e8aad111e406477,0xaed957017cc303b40,0x281520246fc9ae40ae,0x7bcd8b7808f67223d0,0x3f9f7b5fab735989cf,0x2b3efd7645bc0957a,0xdf3ef147f7fc13623e,0x1026c245e9fab5de95,0x94d5ff2f5dfa02f8ac,0xb766c5bd047d00c2a1,0xf5d80be7204195fad8,0x93301de5dfd06efe82,0xfe8a02f86c5be047e3,0xfebbd276362a202614,0x65ff9f7fe26b7f2c5a,0x59358dc3c47f0dfb25,0x61ecc7c1799fbd0d91,0x48025661ef74a0b1b6,0xfefb169ef8da1700a4,0xa8474530f8fbdfb061,0xf33ef963ff3d8b803c,0x779fb1ba6ee1e0bdd2,0x9eb2ffcfbff177c35f,0x24061373c2408a58f3,0x14a8971a71840ccabc,0xa83d7fadc37805421,0xfd4adc22fb40540a18,0x883bb6fc44c5b71ba2,0x20570cab82efbbcedf,0x1024190ddab8a48eec,0x7101210214916e8a2e,0x149edb93bb1]) (by decide+kernel)
def stopd8_52:=stops 40 [0x76082e4f1be14f58bb,0x6d820b93c6d8c185c9,0xc8bb041725d85c9e64,0xc199e2fd3b4f17e172,0xbf2b13c5f9f0823c67,0xf19e0860cf1be78f1c,0x623f9588c197e0860c,0xf04306578c19e397e5,0x493c5fc1a8fe30758a,0xcf0550f1be783e4bf1,0x5fcf17f06e3f82a878,0x89f2c13c4f8769e2fc,0x278bf047b519e33e7,0x6f9159e2fc9f4f17e3,0xcf5c2fc41e2fc11ef0,0x9919e08f3237cf1a2e,0x80478df047]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 197 2673 [0x5eec51412872f06ec5,0x41214840aa15c1ba4d,0x8a0550ae7774547171,0x1c8262430429b8209d,0x1f393e654c5f102a80,0xc2c24ed0342ae0bbc8,0xaf6c903176e229998,0xf70c06d1ee99695703,0xbda03692ed16ebd4a3,0xacf1161da0def11457,0xbbb0304366de76c32d,0xacc587b598b0d9e2e7,0xd0d90870da292ccb1d,0x922c1dd94210e9b40,0xbeec1bb6676eded992,0xb2e7e0dcecdef861c,0xddd77acf1f7890e3df,0x1c395ff062c3af88a2,0x914b692f60ed087c15,0xec9e571224873fef14,0xc89101b930d]) (by decide+kernel)
def stopd8_53:=stops 40 [0x36db023c6e823d70df,0xc68db0478d1be8011e,0xe3ea78bf1313c5f823,0xf3237c374f17f90f17,0x3acf17e1ba7991bf90,0x1d8ff0723f87b9e2fc,0x887c1e97e21ea765fc,0x7b22fc108797f07e3f,0x863fa518ff0823f88,0xa3f8ebd62bc10eb95f,0x528fe9de3fc238ff08,0xb1016a5f880416a7fa,0x8fe08874bf0416a68f,0x1fc2d7217f0923f90e,0xc4020d53fe1347f84b,0x80d52f]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 223 1162 [0xb824ffb376137655e1,0x70529f4171c297f30a,0xa780832ec524a7a0a7,0xb1720229f014dd6e6a,0x7768e08b768e0c337b,0x2e419bcd547405f058,0x41241930c05f05c911,0x7b368324a730a70098,0x966822ed24a7b0944a,0x7fb38ca683145d7671,0x94fc0b174ad171c5c3,0x22397a2950014fe522,0xedf61a2a049fc48f06,0x852f45c4a830a821e,0xd22edd9d37708b9615,0xa14a45a5edbd376f74,0xfd254382d5a4a863e2,0x7b17342a20a71c5ab3,0x28a4a8939576ece9bb,0xd6cfe2488f4a7f212a,0x91f14a800a8c0a8b19,0x92a242a0467477a39f,0x614fe73f4980e65277,0x66dc5cf0a8a2ede80e,0x500151c151a733f80e,0xa009242d79e80e65d9,0x5478ce5419b7bb3b8b,0xf9ad7ff49504150422,0x7a3a088e24980fd]) (by decide+kernel)
def stopd8_54:=stops 40 [0x2925fc278ff90354bf,0xfc10a497e29328bf7c,0xf07c97e77e3f8a4b22,0xcbf041f25787cca2fd,0xf271044fc288fe0899,0xf3644f821f327e14c7,0xa867c2a8ff5027cbf1,0xa81f65f8e3d42bdf02,0x2a17e0aa4a33e15c7f,0xef100aa1dedaa17e2,0x4822bdb02a87782a97,0x1fea642fd002a87585,0xd567c176aafe0bb859,0x9317f2ee1747f85b1f,0x1fc5fe517ef85fcbf0,0x3c1]
set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 173 2432 [0x7bdc1eacef35bf5983,0xd0b6e22cbce5a79fd0,0x241522152043fbeca2,0x31e549909dd7fb6795,0x4c11b40c703e4ca94,0xc14ec14b04254a8517,0x93067c549854892952,0x1aba49eda5693a6ece,0x8872e5db952243dab6,0x26133bf69eda7b72a4,0x1427d32f37ba65db95,0x8d0f74b3c33bbb26,0x52e013014b41dca4c3,0xcedee527772dd95301,0xf5d94ee130e7254a90,0xf76f7f152e52b43f76,0xa992ee52a58a49edc3,0x64d1e2fec327b7a5ec,0x8a8f16a8b0a387045e,0xaf095362b3acca9a16,0x6dfbee9f88acde7b9b,0xa7945e1312]) (by decide+kernel)
def stopd8_55:=stops 40 [0xd2bc3b6517ef83b4bf,0xfcb06513e7863f820e,0x19f27c24c67cbb85f1,0x9305a8eb19f944fbe,0xfd45fc308fe153a8ab,0xf1c7d457be05a8cf09,0x4ad46787dea2fe18c7,0xbc402d477c32822bc1,0xa8ef6c0b51de0926a3,0xce3fa005a8eb042cf,0xfc368ff0d63fc348ff,0xfc9779041cbf1020e5,0xfc10fc97f0de3f8498,0xe6c7b0457e57822692,0xc21427cbf0852612fc,0x85c85f880852f]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 180 2716 [0x8997d3baff6693959d,0xc945a2db9e3645ab6b,0x44fd8e193f1994d287,0x7b45570abb65f1b22d,0xf8313876ed967769d6,0xe63a1f879a295ad461,0x755b98dda764c6eeda,0x9bb69b98ddba39633b,0x960ff5cc69d2afceeb,0x98d081302983f0ede1,0xc0980a459e3be96466,0x7cb25f2393bb2e48d2,0xc1fdb770b3afb23747,0x193dbdd8188d0ada5c,0xdd3cf9a3c1478b3ab5,0xd3cc9d35f83179d2f3,0x8746ac5bb151aa049,0x73a70deea8ce613125,0xbaef5efa5cf830892a,0x1f51b]) (by decide+kernel)
def stopd8_56:=stops 40 [0x8854bf8731fe1c47f,0xec24c417e1262011fe,0x358af55b1fc24c11a3,0x5e1530ea57aae8fe15,0x95e152a0a57aae8549,0xc8ff0ee3025f854a96,0xc606517e30216e5fc3,0xacbf27d945f821812f,0x930f82fc9dfc176089,0x5f8805e0ff55b045f,0xbf87b1fd002f07d88f,0x468257c3e8fe089dc,0x12fc406097e68358af,0x63fc408ff0fe3ee40c,0x438fe9763fc428ff10,0x11123fc]
set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 186 2730 [0x911b9a793ce5bd3ce9,0x230a24b9f523ff3270,0x4d0f9e7f17b47d6b32,0xad0f80e453b48cce4c,0xdac8725a1f464ad2a,0xe3e2970b43e8e90db0,0xa1f47f0ac80feb43e8,0x7cffa95a0f9eb83e95,0xef4fc53ff3a7ae4e9d,0xa152520a059fae8e2c,0x49d32da4d6ab27b40a,0x26022fc7e7f7a8e1f1,0x260f9e973e091b9f30,0x89a7fe71f7baf74851,0xf3a76d20935b97932f,0xd7a11264e70c5fa1bd,0x716fec707922f3c55d,0xde0449f63c32557807,0x8a6f96cd18bb7d6d24,0x31d5265e3adfd2c1e4]) (by decide+kernel)
def stopd8_57:=stops 40 [0x7345d880b72fe22c7f,0x84fc4697f902dcbf0b,0xf84f90f97f11e13e5f,0x5f84fa7a97e9e613e5,0x413e5f8f58fe3d613e,0x27c107397e13f58bf0,0x1008ff0e7644f820e7,0x2fdf02b87fbe105fbe,0xc08d1f6f90023edf5c,0xdf7c0834cdf7c68bb7,0x2437df02b86fbe1008,0xe0468db7c8011b6f81,0x8fef83dcbf7c1d65fb,0xf9838fe1f660e5fa4e,0x62fc107d97e1f71225,0x7c107a97f1263e87dd,0x20f52]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 353 2741 [0xb409e19f4bd8e7dee9,0x787883d347c347c33b,0x578ba4093e524ef974,0x37373a3fad97031b9d,0x1d690a621ba3ceabe9,0x75407000d49bcbf9c,0xa5e537a6e03812f0f1,0x7973701c097e78ce80,0xf9fb9f480e04b9de70,0x4b9d7ba453016cbf9,0xcbf91e19254ebe780e,0x127545d304a00bedd4,0xee1b9af49c91eaf77,0x38dd5649631d701020,0x5c1c1f6aa493838942,0xf7495c9c4a21c6e75,0xe385c6e2528280d612,0xa8094c094609484a3f,0x6c367fe37c628be80b,0xbaad8d9f7b1ba03d16,0x6517508fe7c07a39ad,0x525a25386e6c7f1cb3,0xf3ff66371659b0f194,0x37ba2ea8254029198c,0xd312a4030991cdd6ab,0xaaf4607ab3a04f1b55,0x12815211b8d344bb73,0x8ac52ad635d273e255,0xcd961926ab9f01e856,0xba3c3265c6c612ac7f,0x9a53b2026cc76c553d,0xb81062d175c12b0030,0xb494eede9ada6c63bd,0x8df9dc31a2813c2b12,0xed9807739f2cee2040,0x6e0f0fcabdd2257074,0xcec348a664bc5e5e5d,0xadc06f25cee301bcaf,0x5b8bf52b7856f4c254,0x2eb93cf1231d2d7272,0x3bae756d927444b11c,0x4913896438502b8]) (by decide+kernel)
def stopd8_58:=stops 40 [0x57a57c4a8fe1eac89f,0x17e22517e57b58af04,0xf052991bf28d1772ae,0xc37c402946f8294c8c,0x9468db400a51b60a55,0x7e3eb28bf131945f82,0x253237c376517f9251,0xc3ae517e1bb2991bf9,0x6cbd043b65f87bca2f,0x822592ec144b976087,0x997e2034cbe047925b,0xd3345da00d32edb06,0x7ed84023fc5f434cbf,0x84023fc40b397ed841,0x7f881f72fc118297f3,0x4023ed0082fd00804,8]
set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 337 2764 [0x2adf5e1a4e80d66b9d,0x6663fb3fcca15b838b,0xf467d6abbb880f409,0xeff832161c75c57b08,0xab794073369d079999,0xa25a90e7cb5c52b44f,0x3d19ffb095a42d364c,0x7b2cb3569309a25a00,0xdb810610a25b18dff2,0x856902edc0830d9dad,0x99d169ada22ec825b,0xdd7d7875f5c4b80073,0xc53a2ebc3aff40d297,0x9da3d289865e2775fe,0x6a05698764832c9d5c,0xf8ad63995aa528eae5,0xfaec9fd4edc9ddabe3,0xb0a56b94939479d1d,0x3e95b22be3495b013f,0x2852b702b6cf89cada,0x5b095ba13758cf0a85,0x27b38fd48b2f367fa9,0x2877d42742d7f92b5c,0x43ad2b644656a9f604,0xcadf01e1b68295bc,0x2d2039856d0cf6656b,0xa0a04092cb01847be2,0x25708570109db5c810,0x5225f1ef08f8fbde4b,0xc2b88f7fdc8bc0098a,0x17167a4eca846852b8,0x57214e7f1e24fe6f43,0x4f7b3dd17de2f00f12,0x37bdf0d3295cc732b9,0x5c898c0c1015ba532c,0x5057485740573909d7,0xeb3de76cf482f81257,0x7e97a52bb0061a59ca,0xa44c73ea79c2576949,0x2bbc26ceaacb452bb8,0xa79fcead74af00f585,0x76f15c04a7550a5f67,0x80e45257605769bac,0x9bd]) (by decide+kernel)
def stopd8_59:=stops 40 [0x345f880468ff4020bb,0x2fc41a2ec402347d88,0x867f8e988047f88335,0x9d4bf17d105f88043,0x8ef10c8bf100991de2,0x105f85d880477881c0,0x7e20e74bf1060a5fce,0x73e5f881c32fc74c41,0xfc424f97e74220bf10,0x49c25f88045f881a12,0x85fb60570ff4970be0,0xa00570fb167b85fb6b,0x5c2ec11ab87da0b85d,0xef275b85f8bedc2fcd,0x4bcbb0424a5f82b8c8,0x1b242fc106897608]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 509 1215 [0xaf20af105e104c8292,0xc28dc789e808c12114,0x80a532052f8ce4f2b9,0x2b1c2b0c5a0309294f,0x2f08862bcca4ad205,0x14995de4bb4553857a,0x576804c1c95663d761,0x3e7a5cf8257a9cc9d2,0xd2ecaf6252a24144c9,0x5769cab2bdc67edcaa,0xa4f490b3813015f052,0x127494ca4fb4095c24,0x1295f60257d057c9ce,0x45250955a49f57657b,0x93d411844228bc4099,0x15d64fb4574051c00,0x315f8525620cfdb94c,0x3ce52be05708bc4734,0xebbcd9caf60bfcbd0d,0xd9c0980aef0bf4f24f,0xf7c73e295fa09964a4,0xfc338af407a19e0308,0xc34e394b003995fe15,0xc05808cf0d2cfe71cf,0x1f649949ee21a71e04,0xde530960433ca4eec3,0x434d3293863ef13293,0x62e9204685721293e0,0xf02bdc2bcc2bc084a6,0x8858190fd2ab02602b,0xc1096f5ec99251c84f,0xf182678c6130c2c142,0xc15c40c1068342f902,0xf78f620dc215c6160,0xc1c7818716727c8231,0x1e24f2c282c242c202,0x85948bc63c3a584e7f,0x9e3fb0d7c586858605,0xbd8fbc4d021979fbd,0x870f4a0c22688ce4ca,0x8679fcaee391348565,0xb0f2e8e9c2d2ad02c3,0x81f4b9f04af539f3f8,0x44671ec82f89a63c58,0x72ab1d3c67ad2ab82c,0x6a92dd2c44784d4216,0x308f7c73e3d9857e82,0x7f1fc5890f407a19e0,0xc4d621fb979962633c,0x3bd8407a00611ef8e7,0x4ca4fb14b115096043,0xb0e657c0f7be1a55bc,0x64d5c9f709fa99692b,0x2119015b852483f537,0x7de4a3ad44a3a3193f,0x50e45d9c41149fa396,0x677ffec9fb08c9052c,0xd2039057c12830cbef,0xc24e92bb0941179bc2,0xaaf9edd9e0e50697b9,0x150ddecb7be32958a0,0x15af7c407a19e57fcb,0x5bb0c9e74bfe0cb162,0x445ff39247f27f886,0x292c5c3b65e169280,0x57a9db93bb845e4060,0x43a2d23009283764c,0xfdba299c2c6028ec28,0xd3d8963013f9f7d24,0x8dbe50184669a0d234,35]) (by decide+kernel)
def stopd8_60:=stops 40 [0x4868bf4090bb4090bf,0x7497e2fa90bf4868bb,0xd036047db61f72fc10,0x811a3edb1a2fd0362e,0x5525f8748fed8d176d,0xec127d97608e94bb04,0xe68bb167345fa01672,0xd824e32fc11d697e2c,0x86f4bf403ee5d82345,0x4fb4068bb4008d1f60,0x8fb40086f4fb40093f,0x3a9762fa80bb17d400,0xd6819176801323ad01,0x761768011d6802a411,0x22af2fc113197e8011,0x44c668fb335345d8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 376 2729 [0x5f0534a393dcfee4e9,0x5252b7c2c640184279,0xd836db62969dba145e,0x345377f7040d495902,0xcb170aec3ee095bc16,0x2929daa845e625dbb3,0x203088ef7c65151d96,0xe22967e97c92df971d,0x2a762912c5078ae30a,0xae4fc4b1c0b1b1658a,0x1c9d80be1434760a2,0xb2780be0b765052257,0x476ef1049fa3b2c6cb,0xe102400ef9bbdbc93d,0x5f09da75e82421104a,0x2f874dfeadcec5a40,0x2090eece80be163a02,0x9090c179c135c5b821,0x24e53ad402f86cb1c3,0x546180be1dedf93a2d,0x628ee4e2f53cd7c1c4,0x7be167a45d15b835f2,0xc78c7dff52f7be526f,0x45e90ae52984b1f012,0xae6250457a9db93bb8,0xa748be202f976293a4,0xbbb3b04ed993cb1e29,0x69db80be163e0a741b,0xd3cc05f2117a8a650,0xf44830d2f7d2964003,0xe92bb0941bb2776292,0x964053480e600be0a4,0xdea79adbb2c84bb156,0xe927c90b164415dc17,0x92777ef2f6778aed2e,0x11cc4d936f7659184e,0xc433dd261fbb47ba59,0xa79bc5788b7843f484,0xb220af21e2f80e413,0xbedfeeb7e8bb794b24,0x3803994964c164a2dd,0x90af429a4b2811d259,0xa210feddecb242ecb2,0x39057c1496560a4cb2,0x132bd4e7993dbdd8a0,0x93a241470f964653f,0x6059094933b277405f,0x64673ceec5dbdd8259,0x3ee4e9bb2be40f9]) (by decide+kernel)
def stopd8_61:=stops 40 [0x455e68fb049fe68fb,0x17d0468fb04a0268fb,0x23ac9d4d1762fa68bb,0x7608d1d669917608d3,0x5f822652fc11d797e1,0x1e597e08c64bf05132,0xbf04a065d823a72ec1,0x106e95e08774bf0590,0x46f0428a57821312bc,0xf55fc85f8eee42fc51,0xe42fcf8f217eac390b,0xf9142cbfc913a5fc4d,0x225fe450f2fd437217,0xf245097f13f90bfc8a,0x74bf1dd0dd2ff2242f,0xa5645dc51b22ecf8c3,0xa0ec8bb8]
set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 300 624 [0x9df2095f4424e92941,0xe11abb2c74285cfa0,0xf20f2bec2cb46747db,0xa3b2fd47fa4e97f68e,0xda59700fa6fed3ddfd,0xc057b4e83cb2f19fb7,0x93da096622bda4e92c,0xb0d259982966443b49,0x3c3276e5960f53cfe5,0x58a857e98d5a6597f2,0x2cb82c9447577be24e,0xd5b249c1d525996527,0xe37da9e864c2cf48b9,0x60fa577be3293fccf4,0x497da89e12cbc2c98a,0x4526927072c582bf8e,0xc22f7057f948b9d5b6,0x258012822bd4edc9dd,0xed5f1a5fda275b149d,0xa7e949960433924e4e,0xa4c3296622b2ca0791,0x9602138f0fa3b6ec9a,0xcfa53d8a947c14462d,0xa13f8ad12bf2cc02c9,0x504947e14481606160,0x4d32c9a30d7e599059,0x516cb0405377bf5d86,0x9666132cac24a400a2,0xc9565c324b350b3425,0x844929042898565fd0,0x1251d7568ab2cdc2cd,0x1d167216701dc380e9,0xacb3a36b3c074f6770,0x3b4b3b16e1b3967422,0x2dfdb3bcf488b96764,0xd159678225810cef3d,0xaaf5fe83b49fa994b3,0x13e659b01fd]) (by decide+kernel)
def stopd8_62:=stops 3 [0x1523ec538fea12c8bb,1]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 6 2871 [0x1cf1a71bb2]) (by decide+kernel)
def stop_d_8:=(((((stopd8_0 ++ (stopd8_1 ++ stopd8_2)) ++ ((stopd8_3 ++ stopd8_4) ++ (stopd8_5 ++ stopd8_6))) ++ (((stopd8_7 ++ stopd8_8) ++ (stopd8_9 ++ stopd8_10)) ++ ((stopd8_11 ++ stopd8_12) ++ (stopd8_13 ++ stopd8_14)))) ++ ((((stopd8_15 ++ stopd8_16) ++ (stopd8_17 ++ stopd8_18)) ++ ((stopd8_19 ++ stopd8_20) ++ (stopd8_21 ++ stopd8_22))) ++ (((stopd8_23 ++ stopd8_24) ++ (stopd8_25 ++ stopd8_26)) ++ ((stopd8_27 ++ stopd8_28) ++ (stopd8_29 ++ stopd8_30))))) ++ (((((stopd8_31 ++ stopd8_32) ++ (stopd8_33 ++ stopd8_34)) ++ ((stopd8_35 ++ stopd8_36) ++ (stopd8_37 ++ stopd8_38))) ++ (((stopd8_39 ++ stopd8_40) ++ (stopd8_41 ++ stopd8_42)) ++ ((stopd8_43 ++ stopd8_44) ++ (stopd8_45 ++ stopd8_46)))) ++ ((((stopd8_47 ++ stopd8_48) ++ (stopd8_49 ++ stopd8_50)) ++ ((stopd8_51 ++ stopd8_52) ++ (stopd8_53 ++ stopd8_54))) ++ (((stopd8_55 ++ stopd8_56) ++ (stopd8_57 ++ stopd8_58)) ++ ((stopd8_59 ++ stopd8_60) ++ (stopd8_61 ++ stopd8_62))))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 (LevelN_append stopl8_1 stopl8_2)) (LevelN_append (LevelN_append stopl8_3 stopl8_4) (LevelN_append stopl8_5 stopl8_6))) (LevelN_append (LevelN_append (LevelN_append stopl8_7 stopl8_8) (LevelN_append stopl8_9 stopl8_10)) (LevelN_append (LevelN_append stopl8_11 stopl8_12) (LevelN_append stopl8_13 stopl8_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_15 stopl8_16) (LevelN_append stopl8_17 stopl8_18)) (LevelN_append (LevelN_append stopl8_19 stopl8_20) (LevelN_append stopl8_21 stopl8_22))) (LevelN_append (LevelN_append (LevelN_append stopl8_23 stopl8_24) (LevelN_append stopl8_25 stopl8_26)) (LevelN_append (LevelN_append stopl8_27 stopl8_28) (LevelN_append stopl8_29 stopl8_30))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_31 stopl8_32) (LevelN_append stopl8_33 stopl8_34)) (LevelN_append (LevelN_append stopl8_35 stopl8_36) (LevelN_append stopl8_37 stopl8_38))) (LevelN_append (LevelN_append (LevelN_append stopl8_39 stopl8_40) (LevelN_append stopl8_41 stopl8_42)) (LevelN_append (LevelN_append stopl8_43 stopl8_44) (LevelN_append stopl8_45 stopl8_46)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_47 stopl8_48) (LevelN_append stopl8_49 stopl8_50)) (LevelN_append (LevelN_append stopl8_51 stopl8_52) (LevelN_append stopl8_53 stopl8_54))) (LevelN_append (LevelN_append (LevelN_append stopl8_55 stopl8_56) (LevelN_append stopl8_57 stopl8_58)) (LevelN_append (LevelN_append stopl8_59 stopl8_60) (LevelN_append stopl8_61 stopl8_62))))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:2483=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 302 302 2483 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=2483) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x2c17e33817e302ccbd,0xc17ed0617e30217e3,0x8617e31617e30b17e3,0x617a30517e32917e4,0xe2f48dc617a00616a0,0xb181425d8c0a12fc61,0x25fa61ec6262ec2847,0xf8c14b2fc3647f181b,0xf1ed1fc60f697e79a3,0xe42e3f8c2172fc96c7,0xf8cd45fd4185f8998f,0x430bf19e0bf085185,0x2b17e31917e17630bf,0x3f63fc5585997e3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 577 302 [0x6cc9ce279da3e658a3,0xbddce668f1287f6f74,0xe26decf7f89d8250d6,0x99628dcee777dcbb9c,0x903e327bb14658c1c8,0x2264e7124fc491f7e4,0x7124ef279ef44efb07,0xcf9a77e377c52d5e4e,0xaafd9bc9ce178b9248,0xa5f13b140e885e7648,0x45e907ac4be76283d2,0x7781aa2fc489275bc9,0x5f5a1d85ff38dd8891,0xb2a7b9c2f4b6616172,0x92a490a5f163928f70,0xc6df26d3ac8c96e09d,0x24fd9459859dda25be,0x1912ef8ec919630f66,0x5a1da659d8ba6da959,0x389d8dd91d93d9859c,0x1649ce739ce7390aa7,0xc76d16db6465892dcb,0x5555897d68f69f6b56,0xa1f4768cedb17396ee,0x89c4c8ed19cb2fb138,0xed42c4f65b1b7a344e,0x49d3a274cacf2d12d1,0x390d99d89c515a46ec,0x56b5fb6ab72b43a327,0x2e725b37b42b4ab4db,0xc7bf29379889b7a8b6,0x6ac4f2d3ed6edbed6f,0x7530e5772c6de8d9fc,0xb1138f7eec41bd8b95,0xaf7f4e8f16489d89b3,0x2b75520acb51ec4bc4,0xdf8add452c6ecab4b6,0xbd1b35baa3585b5626,0xa5788ab704be830b8d,0x3ba2f573db8dbdd884,0x1a586b1c7fce551d3b,0x2ab0d16b1db36b5bd7,0xaef5e2fa1eeecd1a6b,0xd65ac6bf07eac5526d,0x8fa279294b9d17d4e8,0x2e245d56e96fd621e8,0xb5ee4cd4d9c5a5591e,0xb11d93cb123b664686,0x6878dee8d9acb3bb4d,0x1962cddd8ec191d828,0x66f2c09d9334788305,0xd892afd6270b925fa3,0x6fb12756a362feadbf,0x2d76aac4d5d9e63665,0x3b12356a49c9968ec9,0xb549171e5adf19b21b,0xb12aeb7c3799c8c813,0x8ac49c4928b13c51c0,0x3bb44b43f8bf3b2558,0xd76c5f8b9634acb34b,0xaa1b630759626eed12,0xdd9a3876c4ef14648a,0x2df992bf43d]) (by decide+kernel)
def stopd9_1:=stops 40 [0x8c2ccbf8af1fe2b47f,0xb32fe2c47f5631fd5,0x5fd80b32fcacc7f2b3,0x5997e282ccbf24166,0xe167e0bf0850b32fea,0xba3f859b22fc105997,0x8ce8fe4de3f95a8fe4,0x5c0bf097e05ffae05d,0x1c0b701c0bfe028bf2,0x5c0bfe198bfe040b70,0x817fc02dcbfe078bf4,0x917e0b817fc2517efb,0xc17ed3d17fe8217fc1,0xd17fe9617fe8b17fe8,75]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 456 483 [0xe3cd6aa58cb46cd84a,0x685e76b7e62fa7478,0x3bbf7d60685eaebab6,0x5b12c5596f7ed746ab,0x25b562afd0f77668e2,0xe42d524b6a17fc76a9,0x1185c6de48b6628bed,0xec9991a1ad462adddf,0x47e3d3c58bd88a70bc,0xc2fe27ede078bc9155,0xd0d6a3665f2dd68bc8,0x9832259f33b6640c90,0x352e964e4eecbf668f,0x733919733b2fd9155d,0x89c519d92a44abadfe,0x4a593c59f89266b053,0x5e9c89c6e71d3aebe5,0x9f1255c49db54e2f57,0xaf1eefb1964abdfb5e,0x85c51f4ecf1f85e2aa,0xe151ff69d99ad45f59,0xc48c5723e9ca1bbe66,0xba1b9db76c3bde1fc,0xc7a78b3b6fbefd9bf5,0xdaadd2b479c742aa8f,0xa64cf87478b3fb1bce,0x1d366ef9e874672d6d,0x4ec6ac7ecc96286ccd,0xec2d41a1b99e4f1cf4,0x91599668e1cbed3470,0x9a3c592834378b58ed,0x47667ea32f63b86475,0x30c99939e464ccb595,0x338a3794db519e14f6,0xc6594278d1ab23b27b,0xa1c95f8d595aa7769d,0x5167b8c39d2c499eef,0xa974b2726cb2b1eb7d,0x3798eaff5f0aa87d9d,0x644e0d0eccaf8c52fe,0x693465b552574fee34,0xfe2e68e9c81e5761c9,0x5d5a54e8ee92de68e9,0x47f173ba4b51932079,0xea7216ac1f745ad2a7,0x5f391d3aa]) (by decide+kernel)
def stopd9_2:=stops 40 [0xf550bbf428bff548bf,0xf3311fc7547ff5e0bb,0x85dfa2fc17a2fd4647,0xea363ffaac5ffa645f,0xec0d49771663fa8e8f,0xa4bf143525f921a92f,0x7f25f1fc6a5917e086,0x82fc9cc7f3331fc55c,0xf0960bfb026e5f84bd,0xf2560bf5960bf2d60b,0x70160bf1560bfb148b,0xfb198bfb040b70160b,0x6041cbbb078bf4560b,0x580b72fc24ec177]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 432 578 [0xfe8f2a7d390b877232,0x90a4e17769ef3bed34,0xe46862365aceecfe4a,0xe68ca1e9dce87fa9cb,0x86cb69ca1c89a3935d,0x9ca9530e8e8c62c6ec,0x991e985376e70f4e0c,0x287474ea97c6687532,0xaac92dcb9693bbe373,0x371bcd4e57677ba96c,0xaeaa2e3e0ce8353b79,0xfaec95474e5f123a7f,0x92b5dad2a747492b13,0x72464a943a3bbf59b9,0xe2aa8fe2561d18bd58,0xe5a9cbe3343a3161c5,0xa3c5ddb3ac5a1d191a,0xc1a976deed1e2ee8aa,0xa5769caef6e2aae6c7,0x9cb51937899b89478a,0x7f12a4b5ce3aa94bc4,0xb51962acb5b4f8bce4,0x1b1962d3962cc85256,0x156d3999e2da5f5996,0x32273edf61d9c3e2f7,0xa5ac8c99132570e5f3,0xae9ecd183e3d89ab25,0x53fe46ce8ca96b6de6,0xca9f0e5f59952b1327,0x2ca9bb7c8fc7416168,0xd5a8c95aa2743f30a5,0x51ff15f4b153ceb317,0x7478b32753de76d56b,0x3273d0eb3d6da64cf8,0xed925955992c57d99a,0xb387c343733c9e5aa8,0x593d96d99670e5f69,0xf51c323b8b2ccb0d0d,0x64cc9cf232559aeb33,0x651bca6da8d73a7b18,0x7276456464c974a656,0x12b2b5aaed1dd53a38,0x1dc6593664e8747f]) (by decide+kernel)
def stopd9_3:=stops 40 [0x560bfb128bf7d60bf,0x4b97e12e10bfb0c8bf,0xf0972c5f84b982fda0,0xd22fc904b97e12eb0b,0x2fcf447f097145f84b,0xc214bf097d45f84bd4,0x8fe2f63f84bf82fc25,0x2fc104b97ea4a3f9e7,0xeb17e12ec8bf0bb097,0xb71fe2d47f27f1fc25,0x6e5f921372fe2e47f8,0x4289b97f504dcbf142,0x17e084dcbf137f05f8,0xfce042f4e042fc4dd9,0x10484bd383e9c1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 512 689 [0x58b3c9df4392acd59d,0x96bbdb4d9c3bdfe266,0x5edb1f0ad4ba593938,0x5b1b30b17dcb7e7855,0x8a58a5e52c56c74f59,0xedf8c1f4644f8d0c8d,0xdfa8e1bc4a92b274fe,0x4b93d972552dd7e3f5,0x58f187f8b1873a5cef,0xef2fb27b27d1439d7a,0x4fc4ef795ef4a47a5a,0x5d6cdef71e52a25b0e,0x4be76327d2ae936b1f,0xac7da4fd2854af5afc,0x799e96ed25df418a64,0x68a5a2f1e9e77f10bc,0xdbd1e3af7ae5485f8a,0x87c5ee495bceddd0c4,0x3cb6962f72654fe933,0xc9587c4a9962cf9c3b,0x16b1cb4d34b4ee30f4,0x32991b3c75f77b314b,0xdb8ba9254a69abbad3,0x255df8c297b7d3252d,0xa5f19aeeb51b3c75f3,0xebbb347afc559b29e8,0xe39b6aefe6556c3c4b,0x14b41d2d2559b6969d,0x513adf99e9fb24b1eb,0x2fb764e4d5c9e33342,0x8f933a4d4d0f44ee87,0x39d5014ec61fe7aa8b,0xc4ed340d7d3a51392b,0x44dbd9c5ee3c34b272,0xe35773a4b7051ebeee,0x78aa577791b3c7ed7c,0xac93f4eb57717ab775,0x1f8aee8d56777efb8a,0x75f775bf95a22aeff7,0x1345f0985bbfd47b3c,0xd8aae3d3c5b1a79a75,0xf6c3b32a2ebec7064a,0x74d9c3d306a9536640,0x559352e2727b7660cb,0x2774397d572699a5b1,0xcefb27136fc7bf54be,0xb1777e5ceea4a8a5c9,0xc0f5a4efb739e275bc,0x3ddd1d39389eff12f9,0x3babbfc496e0aa5dfc,0x739cb7539ce75bc98a,0x2545af668d92aefdce,0x4e07ad275]) (by decide+kernel)
def stopd9_4:=stops 40 [0x42fc20a997e42210bf,0xdc24477091085b8488,0x7f2c3f842c57840df2,0xa63ff61ffb042fc34c,0xda042bd80fe11817e7,0xdd042fc20a2fc9042f,0x85b80085f840f12f,0x2085f84cc5f84205b8,0x54bf0b5085f843c5fa,0xfc208397f50217e103,0x9e0bf093085f842842,0x2fc205b97e10304bf0,0x2bc1042fc24a2fdf04,0x2562bc2322fc104]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 984 778 [0xce4bb0e19c0b49a32,0xd8cff999034619d00f,0x826f067a2b0cf05a19,0x970cfca5e96ebf10cf,0xc01989af2c434039de,0x6840682531419d819,0x45034403433ed8d2ef,0x68dbad7e21a31f03c3,0x501a481a401a397721,0x1a701a681a601a581a,0xbbd3141a881a801a78,0x8438664529456f0d48,0xb01aa8f06a806a6067,0x1ac81ac18f0d5ce61a,0x1ae81ae01ad9f61ad0,0x757d321af81af00f5a,0xe2757d2a1b0147d232,0xd8887bbd3a30d84c5,0x6603653ec36403631e,0xccc227e0d9c07ad143,0x6d006a66b86822b0,0xf61b501b48f06c406d,0x1eb436c1cdaf9e1b59,0x1b781b701b69f4bf3c,0xb88b62f575d5921b80,0x98addfbee2a921b901,0xe862acb7bf6ba3661b,0x3461bb9886ec06ea06,0x80379037816d587bbb,0x83636b0dec0de85436,0xc1ac1f06fa4b86f87d,0x67a067206682fe442,0xb401aa14c50684067e,0x702070006fe06fc3c1,0x100e0cf838201eb758,0xfe21c302f1550e140e,0x494c50710230e1c66b,0x41c581c51f06c0621c,0xc2942c43d1bb4bfbab,0x1c781c701c681c601,0xca01c981c901c881c8,0x81cc01cb81cb01ca81,0xce81ce01cd81cd01cc,0x1d081d001cf81cf01,0xd301d281d201d181d1,0xf090ea40ea00e9c261,0xc294a5068e2bab6831,0x1d601d081d581d501,0x75e7d875c075a3c1d6,0x93e7ad0ec073ea1e78,0xd981b801d91f07624b,0x61db01da81d601da01,0x1dc12e1db9f60dcead,0x8b178640063406b07c,0x3ac0556a6a0d20c7a7,0xf00eecfb0ee80ee478,0x3f077c077a03d6eb0e,0x3bf038c2ec3ad67dfe,0xe34bb0f893461e000c,0x3eff1216643c129ad0,0x3c303c23e97a6e91d,0x7e1e86d206c62bc359,0xea6ea5fbf752838e03,0xd64643a203c503c43,0xcbd375dfad0ee40eb4,0x903c803c73e0f18a41,0xe6643cc03cb03ca03c,0x4b879a2367df863663,0x881e801e781e717793,0x6d406c856341ad01e,0x9d071e06fe06f006e2,0x4607a807a607a477ee,0xdf81dd01d701ad0c87,0x3d703d603d501d3741,0x3db03da03d903d825c,0x7c0f78a6e83dd03dc0,0xb6236618e1c667bf0f,0x81b901b581b2958d06,0x6321d201c801c001bc,0x7c003df8776075e06b,0xce3df87c607c407c20,0x33483cb0e4426df8d2,0xd10e7bfeeb3eff1d3,0xc56341ae0f5bc35531,0xe0f900e480e04e786c,0x401f381f301f28ac1b,0x9e1ae0c874a5ffce1f,0xbf0fa80fa473e83bc3,0x612ff60f9c3eb03eb3,0x39e1f781f701f681f,0x3f3290fc80fc4783f,0x3f62eebe7f83f503f4,0x41fc10fd8b9b9c3f70,0x3f91e07df87d673b9d,0xa65fec3fc03fb03fa0,0x7bfeeb3eff1c333ade,0x1ae8f5bc356310d14e,0xff3f7ee955dd62d634,0x7d677f086ba321d317,0xe07fc07fa5fe0f5f38,0xa9ba4788802080007f,0x416880607263d1008f,0x4e1c40704060405040,0x20043941ed374cc1e2,0x70e1a50b51b30ca410,0x8c9d20fe10240e545,0x4872c5d870d2c5a195,0xd30678814330cac07,0x988162dfb9716ef387,0xd345b4e8c32c040c2,0xe1034f839803971587,0xf264c40f040e040b1,0xc2089f13fb97062080,0x73870d387a8d9865a3,0x41329f3d688240732,0x34f11865c135a8c414,0x90f07340a1b99761c,0x7bafc65cbd37420a82,0xc5ce707a79de970e6c,0xba97bab69ebc335310,0xe08e786ce2bc35e29,0x79c41704163e970e70,0x25c3bd39e1af01d387,0x4c41925dee7a6e8418,0x1b041a25e9ba26b79f,0x3e083c73c41d041c04,0x84408424bfc2101488,0xe0f2e926f084808460,0x1d6d3d7866c6218c1c,0xef758aaf0d7ca6ea5e,0x8435f03a829ba973bc,0x535d3752eb79e9ba97,0x429042804270426042,0x1393bb2fc32f031e0,0xa86c006ea5357d06a,0x91ec78854073a0a1ba,0x856521f012c3da03c,0x587dc3fd3587da07d8,0x20d1f4b97f842d0988,0x31918d8f1094d620d8,0x19f019d01f0cdcdfc,0x81486ae52741a301a0,0xda06b02a1bb021701b,0xee6d0708070606dc06,0x17949d4fb10d46e56f,0x221982190218821802,0x20780077c076206b05,0x86807c207b60794078,0xe07fe07fc07de07dc0,0x86e086c086a0810080,0xa0826081c081808700,0x84c083a08380872082,0x7608742a1c594884e0,0xa0cc02443c3ee5c988,0xc2b4bd06a23d2776b8,0x700f2c7b1ff073e073,0x6b0fc0e787c44b0f,0x87d48850083c73d688,0xc64b0f740f30549887,0x852083e080207e207]) (by decide+kernel)
def stopd9_5:=stops 40 [0x68e8bf6828bf24d0bf,0x6840b76800b76800bf,0xda1e2fd1342fd4ac7f,0x4bf093685fb40b52f,0xfed2517ef9a17ed03,0xd9848fe107f1ef1fe4,0x647f2bb1ff90f66163,0x182fc9182fcb182bc2,0x182dc0182fdd182fc5,0x182fd1182fc8182dc0,0xbf093305f85a982fcf,0xf28c17ef8c17e18260,0x2c79a5fc5d8fe08c15,0x5a2f4bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 743 929 [0x10fc10f810f410f42,0xd688824b150c7c9110,0xf1b0c7defdafceefca,0x2a2228222022182211,0x422408887a088e088c,0xc1128f8d1124c60caf,0x7a844d044c20d85112,0x818c44f044e1e10f49,0x2fea7ad444513e1622,0x982a222918ff23f9a2,0x55ac5988aa08a82a22,0x422b92cecbb5744563,0x12f1661c44e043e15e,0xa7a22d822d022c822c,0x10fcd168845c0d665d,0xd1e46ce9cb1154113c,0x841180117c1178c445,0x88a0088068d44ccb11,0xb223182310f6b148d9,0x2590503adce88a2138,0x65046425ca463fa3d3,0xd77918fdd667446504,0x23382330ccb8fa2f59,0xb742351088d208d02a,0x8d808d66b342328cc,0x5dc45661e0f2c988da,0x914590d03bd2fd08dc,0x8b24f7aeb33a23290e,0x11c0ba23782b391523,0x4474047304723111c4,0x3e23b023a8b49e694f,0x149bc088f023544772,0x711e411488fabc8edd,0x88f82a23d823d12f18,0x55e423f12f13a23e86,0x4ccbb42400f447f058,0xc1204c794b39a89ae7,0x530445044424d85111,0x588c008b6131158644,0x67046605c448204622,0x4624184c474046f04,0x312c47605a71214121,0xc788fe08f608f46224,0xb1f2f1668d9c444d15,0x308b622a0acbbb0c9f,0xc4802bffa238023182,0x35abbb347dfc1758e3,0xb3888783c4fbf8f657,0x48746b726244024384,0xaa9d9cbb58f1228122,0x1c091a091809164b39,0x49024882480c891e09,0x565932449431e24982,0x224b8ab224b024a82f,0xac7e224c12d1aacfee,0x499259cb44d72a665c,0xc2624d0c89320bc554,0x8893c093a4b1270126,0x894409420940093e0b,0xc62252825208c4a309,0x54926c78950094e094,0x25682560255825502,0x4890912c012bc26257,0xa0258824c9ae2458ac,0x6809663c259025901d,0x5b12b5423f896a7d89,0x25c1f096e1a4c7f5a2,0x1624381d5825d025c8,0x5551f8e24614f1228,0x7d8395684bb11784b2,0x2dd09527c25e868978,0x8980097e097c3c2591,0xeb347f0984098203d6,0xcbb22620261824d174,0xb1e898a43891a53478,0x825502630f4b96a849,0x6482640263825f0259,0xc33462441dfb226502,0x3424e024a826598891,0xe0968095609981af4b,0x267026694e58986097,0x19a367bf9626802678,0x412b07849d0496048f,0x1f7ec89a203130012d,0xa0049f15d77a2480cd,0xd325a07784d304d204,0x1354135095a911fc4a,0xae09ac33f63f9d1354,0xfe226d0c89b209b009,0x105125c2789223347d,0x3135495684db21784a,0x1fec989bc09ba09b80,0x895c64b4f4b14cc3c,0xd3a31380137c3a26a9,0x71827102510f44e125,0x3fada746272827202,0xa0139c784e61526252,0x4c18b756d3a313a413,0x85449221cecb9a2750,0xd895e09d64b129c129,0x813b496276026083ff,0xcbe227806cb13bc13b,0x9500a24c0f449321ce,0xf22112c097f7f09e20,0x12500f887863c4f304,0x25135c6999529513d0,0x2a413dc13d813d4967,0x13281310130812dc1,0x35813e413e01344134,0x813941380137c135c1,0x39c13f413f013ec13e,0x813b413fc13f813a81,0x46cf113cc13c813b,0x914081404656fcd514,0x6d408a062377e3936a,0xa56a]) (by decide+kernel)
def stopd9_6:=stops 40 [0x42fcb46097e5a2fcbf,0xd097e7aa3fa41fcb2,0x9162fc8847f1a11fcb,0xf12fdd162fc5162fc,0x205b802c5b802c5f96,0x3c5fa22c5f96cc5f96,0x7e58354bf0b52c5f96,0x42962fcb08397f50b1,0x4bf2de0bf0932c5f8,0xfdf162fcb05b97e583,0xf8b322fc1162fcb4a2,0x7f147585fd21fd6522,0x109585d884ac2fc51c,0x167e2ed67e2fc4247b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 712 570 [0xf82c729974fdcc9693,0x81414141056977bcaf,0xf0a104b578a0e13141,0xb318a140a123c1ac1,0xa1c0a1a735bac50c05,0xa711440af888e0a1e0,0x140513118a240a2233,0xb05163114546e6a9c5,0x180a281357ce4af838,0x1805145c12a40d600b,0x451c051b051a051905,0x147c14786e6851474a,0x5230522052105203e,0x14ab8cb46cf164524,0x9c96afe6293029281b,0xa546314a414a07be14,0xb38889a2adfadd6df8,0xc9f8376037525e2cd1,0xec52c052b16d5d7bb0,0x8f06c04bc59a3671a4,0x514c014bcc62970296,0xa2e6bab27e14c4e6b4,0x29902990a86c00a2e0,0x6fc535318a680a663c,0xcaf26dfad14d8376a1,0x85aa1b0028a4e0a6e7,0x7853215171d1f4f2fa,0xa31826e56b14e414e0,0x2990284029d9f2bc53,0x8a7e0a7c0a7a0a783c,0xba28c0b71662a01cd6,0xe8a325387464c11504,0xa55ede523a6ee532b6,0x1a050925c3593e1508,0xee51c7429682940f45,0x59054405433e6f295e,0x52d14f014cc12a8643,0x5181514a4157b794ee,0x11b3772991520151c1,0x86b40a962bc54a0549,0x2948291828d82851df,0xa60ee51c5429702958,0x956321ad02a702a682,0x2de50a820a7a0a680,0x154815441540578a9e,0x6c46cd97729bca154c,0xa0524051c050b3bf0d,0x190d6c7852f052c052,0x401772853e053504ac,0xf2fea597728555055,0x35c1dec5d5d66ee532,0x5301bf14741430efc,0x559151560155ca4556,0xe2568c86b83174eff8,0x42ad82ad06ed0a7e37,0x5f2c1778ab80ab83b9,0x1e157c6fc55e055d1,0x29bbafebb8d2efa456,0x1dca37285622178561,0x815941590158c0455c,0x7299d6f52af77cb159,0x5f7e1ae8ef62eaeb37,0x62e9deee51c34f5d17,0x55c1dca844ae190d74,0x568056718ba075bbc,0xc7856a1e8a3c2bc569,0x7a28f80c39315b015a,0x695a4d18a0652b5193,0xcb57dd169c38ada130,0xf8a402da7474c56e16,0x8ae00adc3cafc2b78d,0xd1bd2d5e08ae2524c9,0x311ad15c81484a7ae4,0x1b7942b9174526b457,0x4ebbc1ddef2bd6d32f,0xc522050d25c35e15f7,0x83aeff85742914c46f,0xea2bc5401bf12bc0d7,0xfa62bb0af79dede50a,0xaf00aee2bdbca26b5b,0xb057a2957d22bc8df8,0xcebbc1e5d24c57c057,0xe37a2eb970d7cd70f8,0x5801af8de52bd69d77,0xde52bd6bbdbca57c22,0x50d80a5915f815f4d6,0x1548151c78504043c1,0xaf02ae82bf948aa84b,0x1098b0053f7159cd62,0x6b15e015dc96aff858,0x1029281b014abf0afa,0x982a40f7d2d5ef022c,0x568358abe37e2aa82a,0x51fd48afc0af237eb4,0x5a26ab11610160c5b5,0x2d3ab4ab89577668dd,0xb0e0b922c302c28f,0x45796becde28b120b1,0x6cc58a058709c5e5a2,0xb182dc1796be162c4,0x4462c280f16b598b1a,0x640163c871638a7163,0x405933ec59205911e1,0x10e8fe165407ad1459,0x3462cc02cb82c782cb,0x462c680d5d3d68b1a0,0x6686568599198b0c03,0xc167816741670166c1,0x5a005167]) (by decide+kernel)
def stopd9_7:=stops 40 [0xf1171fcf5d617ff87b,0x17e287f58289f5828b,0x17e49617c49613e496,0xdc02c2fd607897ee96,0xfd6662fd6102dc02c2,0x85aac2fd61e2fd12c2,0x41cbfa8b0bf581aa5f,0xf849ac2fc215617eb0,0x2dcbf581825facf05,0x9617eb2517ef9617eb,0x8517e4a913eb1917e0,0x7897e49d17e48517c4,0x2dc9002dc9002fc90,0x12cc5f922372fc91]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 754 351 [0xd02d085d50590332a7,0x2d282d202d182d102c,0x502d482d402d382d30,0x168b1c122d602d582d,0xc595b37bdc738a8599,0xb5a3ca86c0632d1b3,0x45b105b005af318b5c,0x545b43e16cc16c8e6b,0x61c57efb3783c5b505,0xa8fc71668a78b1e0b1,0xc9f62dc02db8f0b6c0,0x17fc2dd80f5a2dd02d,0x7d8b7a03c516f016d8,0xbd55a2e002df82df1f,0xe09f06c00a7b50ba78,0xbd53daa9e2c5e1c582,0x22b165825514f6a478,0xbaf761922e10aeb8b4,0x2af0b880b862d8b6c0,0xe2e38aad078b8c0b8a,0x6d8172817241720f8d,0x5ce1517341730172c1,0x8b20122e81f0b9e03c,0x5d11516d8175c59b15,0xacec5d405d316c5d20,0x31754ba2d6b346ad7e,0x88b100b1725983c518,0xd102ce08c5913ea155,0x305d705d63e379c542,0xc716f816dc16b46436,0x2c7a2ec071d1bd0ba2,0xc7485d2d16f816dc17,0x1e8bb42a28bb203379,0xe858a3116243ee8583,0x5a3059d118b243342,0x86c80bba0bb81bc5db,0x2885e2df82dc02d70c,0x982e602e182ef06f43,0x2ea82df82dc02c182e,0xc20bc01bc5df019c94,0x821947250bc60bc40b,0xb3c23164c667e50b0,0x2dc82d78c86ca0b48,0x5d405cd05c405e2e0,0x40143285c005b90584,0x1aa29bfef1645e505e,0x9415a1942f17245a51,0x21b31ae2d302cf88c5,0x178bcc2a2dd028b603,0xea1942f382dd0aebbd,0xf482f406f57ef5de07,0xc2f582f5188a8653c2,0xc3df66f17b4078bd87,0x9169c668d0cac6e8bd,0xdc943689e16c4645c,0x7bc17583b50da145c5,0xc4162f806ff96d3a31,0xc7660cdf0ea8af3d17,0x80f574f5a8d98be43d,0xa2d69347cd6a3262f9,0xbe80bcebffacd183b,0x155b4e8c55bcfecdff,0xf062fb80ff85f605f5,0x7579ebbd668d5e7f66,0xf962d3a31568bf023a,0x8649bf1c5a821f6926,0xa6f16a41680871654,0x91516ec16c837186ce,0xa05bb155b0c93e685f,0xf5a2fd8abc72d1bc5f,0x379cb42fe82fe02aa0,0x203de180017fc17f8,0x46f16a867c392b628c,0x8deb7693f62d9869cb,0xd6a272d1bc5171c396,0xb2e5db22c60301029b,0xd80a71f2c9c5ab098,0x7881768786030516d0,0xa238bd00c080bc8631,0xc66ff85f30606398c0,0x7f31820181c57e17f0,0x6b01660bb0c9f85fb3,0x5ef05e505e316d5d71,0xa060916d540286020,0x590fc28b82ebc3246,0x10f40eb07baf0c9ba3,0x5b545b60514c812c8,0xbe8c1c2a2c91834183,0xeaa3defdae2d5a7ddf,0x8648c227c308030798,0xf545b60613061235c5,0x5afd59230a830a0b62,0xc300c2e33185817b5,0xc340b791ab89230c8f,0x1d061c3e172498c360,0x4b3043e03ad061e06,0xe187c39eb1c5cb0533,0x231918881884546203,0xc4a0c4843059440286,0x8087e075c0c4e0c4c0,0xba60b980b860a68096,0x78c180c280c180c120,0x2367f4e7a185818501,0x315988c540c520c50,0x180317831703168316,0xc660c640a563231883,0x51cf430487ed0c680,0xa096a0880075e5d868,0xc140ba80b9a0b880a6,0x854178c1a0c2a0c1a0,0x806370636063511b31,0xec14b06463a0639063,0x460a0fda18f418f018,0x904190018fc18f83b2,0x48bfe6713b24642151,0x323219]) (by decide+kernel)
def stopd9_8:=stops 40 [0x938fe4849cbf2478bf,0x17e48354bf2416a5f8,0xfc96a2fc911797e4aa,0x304bf2410a5f921072,0xf923372fc91ec97e48,0xa517e482dcbf244725,0x62fc9022fc911197e4,0x21c578e1fc90e2fc95,0x5795e482bcbf1c379,0xbf2917eb07f0af1bc9,0xa45efc1f7e0fff2917,0xcce6917e7b748bf3dd,0x6477119a45b88cd22f,0x90fe3363f99dd22dc4,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 547 1604 [0x9272a29015080ca389,0xce55ddbdda10188249,0xc301882f99a3c40621,0x22918a662a0daa7aae,0x1afc9e72ae164e8162,0x3c15913763f35b8757,0x54fc4cc95bbb69ff42,0xa26aa3564e576aae26,0x70bcfe932a7e16b7d6,0xaa3a7f3564e1495932,0xd72549ce545b3564dc,0x7635e59538ff4b571,0xe03d846939514aba84,0x3aeac9235d8e53d43a,0x8aab8556452c5519d4,0xeaab32cec4c4b4db2d,0x53f13cba36bdd9373b,0x2d46c4aebab271f27d,0x24be3555bcfeaeb3d2,0xed59b4b4547350ebab,0x51b2df0b2aa4538f51,0x762b6fad6c02a04c8b,0xa802d417d0601bcd72,0x100de76b5fa5047e00,0x9151f5623590d531d5,0x7b6ab00a872b2aad53,0x538949b00de52b60b6,0xeb00de3bb2afed0adf,0xb27b7ca2c48c99abb2,0x24037876caa0b22b24,0xebec791b2a4ec5adf6,0x9cea2b4eb5e192c695,0x502675abdbbd8b7a54,0xde6b9ab1cb7d79601,0xe9016b005431ee6f30,0xcfea826a0240020f01,0x73e8b17ae52bbba01b,0xcf6dd6e36f3654c1a2,0x9ccecdad0ece9f6b16,0x495a63a396727b2ab3,0xc4d6b5fb6394aebab2,0x65bdd72777efb16cab,0xd11b2baeac9236f8d5,0xacb64052baf761938d,0x62d2d1d89c4b3356d7,0x7e251309046416c31e,0x2eedb7599f16202959,0x2a86eca2ceed22d52d,0x680aa2a2f01f4a7460,0xec139d6fc40651515,0x8973ca95bcb1700ca0,0xa7275d0194c55aff6b,0x624b705567e287bba3,0x7395b7851c048400ca,0x19473be2c40651ce,0x28a9018216bd9a3068,0x6ed0e5f59a33765a03,0x407635f897d267a366,0x501d8131190daf396c,0x14781221afc48fd96d,0x5bdcabbe75df1256ee,0xe03b10687b3011023b,0x92b8b24e01d825b56e,0x18f257197cc91fccd6,0xe80c40bd501ec56031,0xd5a7d00f623559ddfb,0x31ff69]) (by decide+kernel)
def stopd9_9:=stops 40 [0x1548be15489f1548bf,0x2917e1e348bf7548bf,0xa917e42916e02916e0,0x22fc2d6917e7a917f9,0xf107a45fd4a45f86ad,0xd22fc306917e10b48b,0x45f82a45fcaa45f85b,0xf8a1332fc2547f0951,0xef97e45a28bf144f25,0xf10d145f8d28a2fc51,0x14517e29217e28c7cb,0x43faa145f8a1a32fc4,0x517e283c4bf7428bf5,0x517e28816e00516e00,0x5662fc8dc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 875 1733 [0x3d3c58bd0d935903a2,0xefdf70c979501a4e36,0x7c4aad0793ce5b575e,0x4a93be77d8372a8051,0x56764efb5c5864a014,0x5194392cc0653156bf,0x7c03b0032989be1c9c,0x3b14679df0b9262cc9,0x8ead8c8b00aa2af440,0xa275de2d9e92366032,0x16d00620d5a3d66766,0xb1bb1b14af51380650,0xc03b0efa03b166d311,0x65225b1a5601545869,0x6dd5d496676ca46cc0,0xaeac34032803b00310,0xc9c5922162963d636e,0xe252599b7e2280c45b,0xd6cbe01d8478920b3c,0x266fadcc0761983c61,0xb2326a2c4e1d95bea3,0xb4cded81c3b1b2dbe,0xfb23796222b9c3b0b1,0x80f67c03b1afc65c3a,0xd8f5d3d8d01d8d7e22,0x89c9dd97ef2d26c48a,0xcd465b577d8806017d,0x5e4fca6afdcefa8625,0x13912245c8ee2cb114,0x212151782e028549dd,0x74dfd23a151214882c,0x8e8f245d3c5e2acb27,0x2fc56e891d8bcbe237,0xab2ad12829209e1098,0xfe216cc95169c1a8fe,0xca9e42f70a2dcb770b,0x42c5f8920be85f23f1,0xf3b7761490a4c85c2e,0xf91f8f4f270a2d1d62,0xe68ffa466d0c281052,0x145eb169e8b8dfe832,0x29002941cf123e9e66,0x2d3eeabf123c521774,0x7885dd09302f91e2dc,0x985a794b26b1de18b2,0x8b20918a7bb997d478,0xfe68ff4245018a5f63,0xa8e2d3c812da405894,0x4538d70b8e0349b49f,0xb7500d263ed256cdeb,0x8b2d142bd7534d5b95,0x7e201a45b174f2485d,0x85f63d3c5938547bd1,0xb23406931fe92b6169,0x692f585871e7fda49,0x47e3953c8593854744,0xb21b57deda1aaf970a,0x5c4872a920204f317,0x6f546e167014a93f9b,0x3afb5a3a24e3b8b3ad,0x29a4ad8c15f6816452,0x6e7923aeaa974a337c,0xcc517f53d6a25f0b2c,0x16ef6a855452c7f91f,0x31ed7550a034858f4f,0x542b4b1b9e2fa59af0,0xcead2ac880d426d497,0x96c9aca2cbecc2cd2,0x57548a56c72c76c038,0x6c40350aebbd68cdf4,0x15f85c701c0174fd72,0x7002cf029602470172,0x3b7d92fa8607abe280,0x50ad380510a4ed64e7,0xd624038048c99e2403,0xe67df5e3d2bf7e351d,0x5a0052e049000d402,0x3214a35493583500e0,0x4cc516e739ce7524e7,0xbe2364167a4ba9fd1e,0x174fbb3faa2fce1774,0x9d9159e9368ee48bdd,0x4e171c0693e8bcee2c,0xc92caaccb3b49f4dac,0x82e80bcded5d365456,0x395d8d17d8e03482fe,0x4dd3594d9d45d55656,0xe8ba7e380d20bd1eb6,0x4b0d13d2545f880693,0x7585b3bf61780c42b3,0x3665d5a56a7b6763ba,0x1546ca9b9a3965766,0x720a601610a00ba82f,0xba8daab4ac92bb9a2c,0x8e8ada57e967a6d29b,0xe739ce700d27189fa2,0x6216ba5ce85e03484,0x5a64a976c1616cf8d8,0x29c7a5567367f6664,0x8b414c810a82f01547,0xe0538f521558159857,0x157457d1734b5d2e74,0x62f270bf63e64b9ce7,0x45255171d1e42ca9e7,0x5f02f991495a2592c,0x17055145e3a3c9174f,0x1acefe1792f7d4eb]) (by decide+kernel)
def stopd9_10:=stops 40 [0x6a28bf1478bf4428bf,0xa2fea0a2fc506a97e1,0xf1420e5f8ad45f9178,0x782fc24c517e10a28b,0xbf239145f8a0c12fc5,0xe2a517ef8517e282dc,0x5322fc2ec517e08517,0x47647f8c31fc5562fc,0xfe3147f33d1fc03a2d,0xe176e8bf04e8bf8c71,0x107897eeab17ee9917,0x7e187fdc3f878b22fc,0xc004297e03517e02a1,0x503fc41fc0782f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 873 1309 [0xba0757194485d7562f,0xbdd562f01541e40545,0xe545ba053f115869ee,0xea3af4f16add47e8bf,0x17fc3c903c898eaa3d,0xca02c7930701070005,0xa3cb1f23f1c79529e3,0xbc75819172618bf1b,0x636402c249bdd87d3d,0xc58f2e0a8eb17b45eb,0xa7f1e681e641e60171,0x9c079b3e1d641d2078,0xd517e1e7816f479d07,0x3a49cc91c947e3bd9f,0x68f0c147e3bd063ad0,0xf29fab56b1bf01be88,0xea7ead1e84147a0079,0xc7a315dad5f0f4453d,0x1de1e041dd4da05a82,0xd5bf0f4a0a3d20aa3f,0x2639082c7a707a635f,0xa3d503d483d402fc8f,0x8f5a0f582a28f560bb,0x51f8f4f163d783d702,0x63899aad0dfa230c55,0xa78f040eec6dfbee34,0xc1498f640b1ec41ec0,0x3ac5dd155a7a3fe1ec,0xd68ffaeada1685bdf5,0xad9cebffa8c5a7c33b,0xf47b43e1c241c20063,0x8b63bb82c7b505e66f,0x28f6c7c8fc7a7a23c1,0x74a1e247d38a2fea2,0xf95a1685f707b7075c,0xb907b811e3d802e90a,0xa85f507bb151ee8f87,0x7a7c8fc7a78b1ef0b6,0x9eeba3169f0c9baa8f,0xd3ed7a063ae83a59cc,0x1de0240b429fcf5de,0x2a538a2f5c51eac1e1,0x47bf11e3df1f0e2c0e,0xc12458ebc3c8fa7177,0xf47c207c107c005fb1,0x494f1f0c1603498eb6,0x7c505963e218ea8a03,0x2b62aa8fa78b1f18f8,0xb7693f53ac06931f69,0xb8f0c9d78e7603498e,0xdd83af83a6068e7410,0x63c326e80fa0f8e2a2,0xdd828a8061b1a14b2d,0xf20545938e0349f2a2,0x7c9006929e8f56efd1,0x2907280501a4f87ca0,0x4fb1e9e2c7cc07cb07,0xc01a03498ff495b1f3,0x2c203498f3fed24d8e,0xa3fea203498eb63648,0xddb237f02aa3e702e3,0x1d84a7ec7b8552c9c9,0x29bc9b54354fe6fa3a,0xb2c943e7839703968,0xf401e141df41db03be,0x4f1f44168e3c8888b1,0xf1c7b13e1e98d63e91,0xe99f63864aa3e49f23,0xf50163c303bf030383,0xa57ec747e3174f7951,0xba2a3f1e9e2c7d50d6,0xbdd864ebfa97baf0c9,0x5ffc3cb8a8f0e0efe6,0xec70a9c0a147ce157b,0x8fc7a78b1f5c1f581c,0x87623e966bc08dfe0a,0x7168f10631e001db47,0x1d18fb02b0e8c5f87a,0x870e3ed0a8fb27cce,0xa0fb6231f701f6c1d9,0x7ec66d2c743ef188fb,0x2836b030b02ea82a09,0x3f083f0004103ef83b,0x303f283f203f183f10,0x6621ad663f403f383f,0x3d0c7ea291fa4561c7,0x662dd061c7ec198fd6,0x663f70add147ed3e87,0x2d1f70bb5411fbc87,0x7bd658aa8dc8fe20fe,0x652cc7f207e436f767,0xf28f5d545c78fd40fe,0x3bb678aa3fa0771663,0x83f3976759e23f30f4,0x1fd4db924eeeeb23f5,0xb3bdd26b0d49b91fd8,0x3fc1fdc464e993b7b,0x1fe0540ff19a30280,0xa35ef03c61c284a028,0xee3fd002c0cc7f9009,0xf87fc054207fb00c02,0x9c20001ffc1ff81ff4,0x4080308021520041d,0xe805830aac2e809a08,0xbb4af55dc0c0282aa0,0xec02a202a1972c65d2,0x36c836c030f030e82,0x404038403040283b5,0x440604058405040484,0x9f0e8c80e080d19f45,0x3c61c0ac11e3b48051,0x88c93a640814901e3,0x6d204c361d1e240904,0xccec81408061e97d0d,0x4670e8f10480701f0e,0xb3478902e102c53205,0x640400f87269903043,0x64fa9bb81185302546,0xf05d92dd95ca150820,0x60cc095076b06da061,0x1a2966ee40a0408004,0x24c20742070206c548,0xf7e140dc2eff7a0a0,0x96ac64d2b743b3840f,0x85dd6d1b3fa04982a2,0x18903e7c40d0281b]) (by decide+kernel)
def stopd9_11:=stops 40 [0xc2ec017e08017f407f,0xc06e2dc0562fc0322f,0xa85b802292dc0062d,0xe0b70010a5b80d45b8,0x16e00224b70110b701,0x16e08016e02816e014,0xdc0562dc0322dc2ec0,0x842902dc86a2dea102,0xbb205b82205b90f05b,0x3247f2158b720c8b70,0xf3131ecc447b8cb1fe,0x1fcc547f8cd1fd44c7,0x447f8cf1fc59c7f1fd,0x8d31fe3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 781 2080 [0x264d794b668c099095,0x6b15e3d07905deeab0,0xe830617ea81322b6dd,0xce0d8c2316f89c0603,0xd76990f280f24c3689,0xff6f765dd3d936ae0a,0x232fb764c9f1201802,0x97aa8acb88da901807,0x276c598796e4761725,0x2e49392a035803c04e,0xf05d74c879628b7c,0xc4eb99671e5ad480d6,0xe60aacf4b061027287,0x820b5ef5514c9a7a1,0x1321e6857746cc0a00,0x30c620c28e5829d2f5,0xa6bb8544043401400,0x4af543150cd5e341e9,0x18001346bdc0e0b197,0xaf8a2935dc80581990,0x268743f44e3629ce64,0xc0870086c0620061c0,0xf500f4c2960a900a8,0xa6eabfaaffae02bf0a,0x636696ba5b2a25a89a,0x746e064466e739cedd,0xbf9b010433392a1837,0xb9983240098437399b,0x1582323a6a191b33d1,0x64e649df5d4c9d8c38,0xf7a867ec6832613b14,0x6e0650665f499672c,0x93258c3a323ea81456,0x654264b1464e665f69,0x1c0a4102a05559e830,0xc29832c012a13da68e,0xd52ef9ad1383cd0808,0x7aa82b30aeca83d603,0x1183327e906a676a5,0x2e75ddce762c91b1cb,0xeb3c0cb8e75dd9a373,0xaec57522b533507ae3,0x6a2fa0cc0049840260,0xe03d8215aee92d13ab,0xa919aad2b44af1a845,0xce64ad8aee5f51b32c,0x6604c8e9c69cdfd38c,0x1993173246ad779323,0xa845f03d92ef0c0990,0x862fa925ab02b50af4,0xa94bb087406682fdd,0xa89ce0d902a1627cb6,0x57af66990f6c0f68e3,0x31692ca71aa7dab1eb,0x272326644f3ece0180,0x89ad9dda0d99956976,0x5c711b1ab2db389d85,0x8ac566419b04c46201,0x6c498d91b39669d393,0x2b8ee429c1bc002b86,0xf26a3100d639b23660,0xed76180ae03386ac97,0xdbadae990f70d367bf,0x3f407800570d8a4fea,0x51806b1759ad9b5aeb,0xce85f962cd1b99293,0x4a1552b41ee9b2c6bc,0xccc7eca2d6ed4e59b7,0x66e964e728750dcce1,0xae82e670e48d4ba86e,0x2e670e026048c99536,0x782fc0600951aba093,0x289ce0d9420a98bb08,0x2284d1190f840f80f0,0x33255e9f6aa9eaf8ae,0xbcc4ecc99b1ab13919,0xf5332c4c462015c759,0xc803c002b84646cdca,0x83236602b8eef29c1b,0x110c05700782597ee6,0x9a0cb1d60b5cad321f,0xe31e965fb346cba593,0x91804c125965aade83,0x2561eeecd1f7e0cf18,0x2602f0cfd8935b2fbf,0x2f1301785565ac65a3,0x58aab0a978d381586,0x8f586aafa87478f02b,0xa44cbc49dd833e17f,0xfc65adeec99d97eb35,0xe63e5e2cd180ae12b8,0xe80ae2b2de93bbf00a,0x5d4cdbf1c7e2ad7e4f,0x7bc7552c65a366b0d5,0x178efc4adbf1668d9b,0xc27843e3202b94e8cb,0x7caebade9c491690a9,0x8f1257196f51b33ac9,0xc592559a6eab64bf66,0x5b9db7e2cd1b22936f]) (by decide+kernel)
def stopd9_12:=stops 40 [0xbc17e10b98bfa998bf,0x3697f99917e0b317f9,0x8fe88204bf26d1fd11,0x45fa2a85fa23c5e840,0xe88d0cbf4410a5fa2d,0xe89913e88113e88117,0xc91fd106497e8ab17,0x31fc40cf17e88cbcbf,0xc5d93d8fe4f678bf10,0xd85c9e2fc29c7b0a73,0xf09e2fc2e47b0b93c5,0x1e2fc60c7f1833c5f9,0x5f8429e2fcf6a2fea,0xc5f823c4f823c5f9ef,0xbb3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 636 2295 [0xb8b2cc1a59c693aca3,0x59668c93a0e2cb33b3,0x6f1dc5ee9295e54bfa,0x276f163480ae2dd924,0x3622f254990f90578b,0xeadbf1668c0551c0f0,0x6af1fb1541eb405505,0xe202a866549947a6a3,0x574953374941f49755,0x36f216cc85eab95216,0x4264742f277c5d7516,0x11900fa8c42a90584,0xb2b30bd5c8ebafa135,0x8ca07d62b478b9570,0x51b99910b2bd9d09aa,0x76b9927f1524e55cdf,0x8166e47e6059bb8ce5,0xc1b302ebab2fdc8cf5,0x6b0c87dc07d80a3a39,0x96b7cc9d2b9e578f42,0xed5a339195dfa52c5f,0x24f2d5d502b87bae4e,0x5c05545d844417e5fb,0xae321f781f68e72b81,0x91bb17eaacbede6d09,0xc858a599356376275d,0xac0570bf6552fd9549,0xb8afa14c87e03dd7ba,0x56e6406b15afd9fa02,0x8aca87e26bbd78bfd7,0xf9036af164d56593fa,0x600fcc0fc8f729d0f0,0x3b5d2fd8d9b5bd3a13,0x65d844617eab25fdd9,0xfa1ef513bea71b7855,0x97ed252ba6d09b2321,0xc6ecca1b15db3a71b7,0x55b995592ff1b7aa66,0xadb5950fd4c5e2fd5c,0x4c900c442ec5565e26,0x9b608d407f05be1e2,0x11e547b5a956a75edd,0x7bf45f3b1b7a366031,0xca3b1018875bf680c4,0x6501a03127899b780,0x3ab780ca2b0f77668c,0x4e8ccd86c7e5bbab5b,0x5f9684dc046b03f91d,0x6e823601fd10e8dd74,0x6d531d60d5af57cd42,0x8a5b1205993d1e2e73,0x1fd805204f6644d1d9,0x4fba2fd7426f02368,0x8dbc0a429cae90a052,0xab0dad96beca261fe1,0xd362ec40a429dbda9a,0x880ae23265cf00ae13,0xa2738057197b739bcd,0xadc299a6df0c0573fd,0xfda02b8ce36f46cdc8,0x4789330724864c9536,0xec499723703423d4ed,0x34432cd183943ceda,0x918bb51e209db34629,0x6bb5575852059924cb,0xb538f2fe5939cb1349,0x70a49bdd860d185f90,0x445657426f8c87fc6b,0x99aec91dddb86d897f,0x5d66f615cc815c2b8b,0x1d92d95daecbfc9657,0x406903363563b6649d,0x3855702b80ab4bb089,0xe2b382700c87fe07fa,0x64ad8b589d762ab917,0x480ae319cc0570afe6,0x2b8cba1015c26bac]) (by decide+kernel)
def stopd9_13:=stops 40 [0x3d58bf3cc89f3cc8bf,0xfc75c7f10f1fd4f47f,0xf820b52fcae47f2b71,0x62fc2d5917e17616a5,0x1aac8bf041aa5f85ad,0xf9338fe1f23f8a48fe,0xfa816e5f8f98fe4e23,0xf0550bfa928bf7d50b,0xfa958afa8c8bf0550a,0xe45fe0bb5571fe3547,0x3f8bf8ff1ae3faac8f,0xf8fe5823f9918fe1da,0x8bf7da8bf093d45d8c,0x5a8af95a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 569 2429 [0xd71f50aab31b122b99,0xfc3699ccb346b32af3,0x946406b1759b59524b,0xb40c88000bc3015c06,0x28bc37628d9da02b82,0x32c1c9b4b3df40b17e,0x288021b92f034c22b3,0xa4bba37a2895bba3da,0x4032ee8dcabdb4e15,0x9eaa7aeb36ae5a856a,0x59c509c408080ad213,0x5bba3272a54ddd1bd9,0x1823902028fbd13df8,0xc952f90d77462b5827,0xc04e4047304060aee8,0x407051e39751aec56,0x8d4d396deeceef44e5,0x152c49e7aa8b8fa33a,0xecb1a5e236faec806b,0xdc093dbbd54527a67a,0xe4e8ef4988100a3e17,0xf04a1c993dbab930f6,0x568b428182048b69eb,0xda36e941a646b166fe,0xd4a903d1e32e9de588,0x29d992b2e9d9e2e73f,0x9e382bed46a65a80db,0x944b3c4be76383624a,0x56d3849c1254ea4540,0x2948a0434a72fa04a5,0x5596b407229f155e39,0x5cba7c59c1545f232c,0xb6c0d42ea34b59a3c5,0xb877bb85a778e5a526,0xccbea70f06d343fb8c,0xb4d9962f726793272a,0x93c264ac50fa6256d,0xdd4a851d674cf654ad,0xa8e593d2b14550c991,0x4e5b3c3e8c9d185c32,0x83e0f600e610c9d3fa,0x2af169d4fddb84a079,0x55247856d54a810a21,0xb7fb492a8c83f52c52,0x1ffa8c9c32a49b9acd,0x1f27e657e84a27c66c,0x5568eb30ad2b5a1290,0x1d192b0e8feab0cf3a,0x5de60687464c95856a,0xe18a14a1d19134709d,0x1f0e8c95c7c38984c8,0x4274acba7c59ab0e8f,0x6ac5551ef4acd3614f,0x9d332565d3b3c49d4f,0x753ddb15b47d52b94d,0xd392cabd50cd12cf12,0x7c705993f695da2565,0xed3b30738c7e24acba,0x93fa95eadb0ed0a52f,0xec65818a9f0d8b2ac5,0xc3d4ad69191d3e1b1e,0x54ed1b4c6b3700e443,0x6d891b2c9df14b332b,0xc3fc4e6fb667a778c4,0x61839e2a41ff363c99,0x9cca194b5d4534e97f,0x34be32320ff1b43306,0xc6a]) (by decide+kernel)
def stopd9_14:=stops 40 [0xfe36c7f8d91fcc5c7f,0x41d917e0841cbf8dd1,0xf2691fccfc7f1f91fc,0x2dcbf0930852ecafc7,0x85945fbe0852fc214,0xf1fc215917e08214bf,0xc5f849822fc8547f8d,0x46f0a91bc2a47f093a,0x6b1fc9f47f1811fd50,0xf05f860f82ec8ac7f2,0xc7f05e0bf95e0bf0b7,0xc12fcd047f5431fc9d,0x305917e1761825f820,0x718ff1c23f860d62fc,4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 489 1633 [0xaa4ef10e3d9844d6a3,0xe70e4d193be2b0e8d1,0x264f080c3a32780f95,0xd87f6f493270e8c587,0xd5274edeedec9e216d,0xdb9d7f4e0de278c464,0xe02de2cc709070836,0x3f1964f214e0919e1,0x32798afd5467a513ca,0xd8f683346acba76789,0x7b501c5991a010e22,0xe5e2c9e944c9e70872,0x1087407b62bfa60aa8,0x2790a7464f404d6c8d,0x1c846a9e744e56a87,0xc6593049ea158727a4,0x670f5fc393d603e9c3,0x9b932798069c3e30ed,0x6eec9e709cab44f602,0x4e4c91d0ec8d208751,0x4f6ecf464f41778f96,0x7ab0e8c993dc024f69,0x89ef0f2a8746ac3a31,0xf03d1a561d1aa2ff46,0x293e413e22deceaec9,0x93e02bf2f5529d2834,0xdb939e00e45393e65d,0x82ab407231e4dd1493,0x2deca9193ea00e413e,0x2f34f654a5479513ec,0x9d00072118f702a78d,0xc9f509ba09ab8fa61c,0x3f213f013ee43f6348,0x4e803dc8aebb13f41,0xf742b0e8f1e4fa84dd,0x61230af347f0b40d98,0x264fe1893f623e9f16,0xb0cc5e1230afc78573,0x6c15048d311e43b040,0x93fe13fc13fa23e9c9,0x6d14ecc5eacba7678,0x8abc46a1f643b840b8,0x2cf1f8a0015c74e4b6,0x99402014810f00f780,0xf0a27f6de993094c04,0x3d07410c07bd159428,0xf1974e4b70ae246a84,0xa0209e911ab8fa6aed,0xe98cb2677d49f50e4c,0xc43938704a030efc4f,0x427fc575ce940013f,0xb27d02810964e4d928,0x503050288ef425501b,0xc10f61205512752814,0x8a1f4650384b78a91a,0x71515e9b2d474deeb,0xae9ceeaf8a0821c716,0xb0e8ca0921ca0211aa,0x2b3ba8a0a118f7c53a,0x594c3d3aa4e1d18f7e,0xf6f762941214183c50,0x945068b5e282ca49e3,0x3dc3d776f4f76bbd49,0x98ab51d3ab14a0e099,0xaddd9a3283cc4a0c0,0x89e203a0f5dc9b2508,0x9547c0007e11b3c59f,0x7c4f101f87aee4d]) (by decide+kernel)
def stopd9_15:=stops 40 [0xfe39c7f8e51fd51c7f,0x47f2cb1fcd2c7f2611,0x17e082dcbf8eb1fe3a,0x1fc27c7f5211fc2dd9,0x89f7c089f7c08bf0e7,0xb1fc71c7f7d58bf7cc,0xaf47f0f51fd5247f0f,0xdca2fc14a27c14a2fc,0xac5fca644fca645f85,0x7f1008bf041a65fca,0xc1242fee0fe0ae17e2,0xf042ce5fb61fdb022f,0x80117680117e087dcb,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 1010 1987 [0x2b73acddc89b7a3c59,0xdccc2942200c05dc9e,0xc06036e4fee2c80c05,0x80f03346ce25090ae3,0xb203c0addeec3c7ec7,0xaa5e3afc7d7e4fee2a,0xbaf54a1311b31f1454,0xa031693d46be5ddf15,0xdde2850565b347afc4,0xe3e30b75f8bc0fc65d,0xa9f2ab61e2b7472ee,0x6e2aa3678b32eeeb65,0xbf1977717e285896b7,0xf1380c0532f1facd1e,0x75b7b9650b94ad9793,0xb2ca1809c3abe34cb2,0xa7e286401ac01e027f,0xac817ab77668f5f8cb,0x8c75ff03f15407d1e0,0x4fa2870286c47b3286,0x2880287c2878f8a1d2,0xf08a0089cc5c9a01a4,0xf5a55757415a015988,0xbbe20348ab9352755a,0xb09d211e4d71af01a4,0xd7e25110510977549e,0x391526d03f555761a3,0x240a232de76ef88f90,0x301b38293c324a250a,0x543451485140513851,0x8f52655ad46f4f5d4d,0xc013ad94427c3e48ab,0x5dfa5118cabaa0e480,0x756994581456439454,0xdceab83cb27018027b,0x51460145e145c145a6,0xc013c9756ad74d5d4,0x28c828c4db94482b8,0xe3c9e5ab2d5274c26c,0x12551bd2d00d64326e,0xf806b29944a2a0e03c,0x403004e74a340a330d,0x3b73b88394447caf49,0x55a95d1d49f451a9f5,0xe3af0180bb8f942ae3,0x6580c013a813626dd9,0x41415b15f845463af5,0xe2538b52455a55a357,0xc28d8bba3664d51374,0xb701ec9268a383e28d,0x4147213ac13646beee,0x7615bbb34651d98947,0xe603b1775b8f966bc0,0x8f40fcfd5bdef8ebfe,0x9d47afbb8f9812e1d4,0xe20e51f051e851e15f,0x70aa99268a3f3eafce,0xc5f5e03c177c591f34,0x900a407825ddebf46c,0xb764a3c0a390529042,0xe926ca4029978f2727,0xa430a42050180279fc,0x9af4a855a346f3b5ac,0xfb0eae0f880c013ad,0x14355018027a7b7291,0xae0f8f28f427291829,0x90148e0a03004fb73a,0xabc8d56857395cf514,0x275c26d029282924db,0x1ac29182914018027,0x25949814964b01e0d7,0x38706a1d714a4e0a4d,0x49e4b34a460a45151f,0xd613948c148a14a01,0x16b9ba01e03a4947c0,0x873a529052898c3cb9,0x9aa978ca413e28e827,0xa552ecbf2950294c17,0x52030052b84e52b04c,0xf14b0073a0b07d06c0,0x2964235cc645204110,0xd494b67329684724a0,0x87bc1d20a2d3194b87,0x55ad14b0532857204b,0xdf08b6757255ca5569,0x948a5082307f507f03,0x80297c297829742360,0x24a424842984075829,0x8c29882670264c25d4,0x299c29982994299029,0xdc29ac29a829a429a0,0x14da5d94d813276426,0xde14dc00f4140a13e2,0xe0148e145c144c1394,0xd5cad14e453f14e214,0xc1d31529c029ccc7d9,0xf405c8057404ba7b,0x55fd59b5c8d7335c9d,0x5bed38155a506c056b,0x41203fb03f884ad12d,0x6253a047b846c84530,0x3a132812e0124414ea,0x771994ec13c4136a13,0xf904f6053c853c08ca,0x253d050b8506850304,0xa8a151484144e14f66,0x9b4a94f806ec27741b,0xdf6b1fa1514e214fa5,0xa29f4964e4eed929f8,0xf0bc8514fe538f577c,0x2a002368c645384128,0xd824a8248c2a082a04,0xa850a840a8339ad25,0xa880a8725f89b80a86,0x2a24292014a2f0a280,0x7ab2f1668d9c4a893e,0xb3ec8a808261e1f3cc,0xa2901eb4971092408d,0xb64a8a0a7d29f8a430,0x56fa5939518132a2cb,0x6954d6b52f32f0750c,0x5484139cc366514fe5,0xb05af951a5246e06e4,0x10a900a8f0a8e11c92,0xa3000810a9209da0a9,0x52c848bf32f07542fc,0x685408540052f052e8,0x980eb1f5974cf1f454,0x94e2455041405f8a54,0x254b054a854a0764bb,0x6137215321530152e7,0xbf655c9e5adeec993b,0x1415d84f08b42ff1a4,0x4b7f454d1f4894cf3,0xc9ec936c17e45583e8,0x65f953652c97eb746c,0xf8ccb272a742654e17,0xa5f2994bfcb397e4a,0xc13d1f12fe1b2a8a82,0xae493b81540153e153,0x5a4a62252655080b2,0x4a046e8456076ecaa2,0xf41b7272a8c2649605,0x611714d9e55204d604,0xe292990298c5a15e17,0xd2a94bbfac9ae3a8a8,0x54e154c154853b73bd,0x5038293ba00e413761,0x977762dd0f937413ba,0x42fa02e536e0f880ec,0x2a0c299829942968a,0xb22807238da2a3c2a1,0x90d5a526852aa42aa0,0x60a9508de2ec8ad082,0xb42494a40720a9e0a9,0x6055585551b725e024,0x921462145452039055,0x1546154c155c155a14,0x13ba155e00e453954e,0x140e5d955a1560]) (by decide+kernel)
def stopd9_16:=stops 28 [0xf608d17608d17e807b,0xf17d045f823352fcd0,0x9915e09917e089d4b,0xe2623f85d822bd90fe,0xff91917ea963f8fa8f,0x17e1ba3f86eb22ff20,0xeabec8bf1dd1fc7759,0x43f9f1b22fd585917,0xf0f71fc3ac7facc8af,0x15347]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_16:stopL9 stopd9_16:=stopg9 (stoph 604 1068 [0xd830282c01dd5143a3,0x557055883e88377833,0xfedc9d92acc2ac826,0x14ce23fd6fa9cea045,0x6d0fe4086e152014d0,0x53e152e7246f84571e,0xee689950992f2125c1,0xe607cab4292a9c2a98,0x56c156a13a7f76e293,0x4c773455c1e6d156e1,0x93e607d19562154e15,0x8d5dcd475529579b42,0x285350534852d898d2,0x98870525488543054,0xaf082a06f0067c04fc,0x2a642a602380f3688,0x4bd0497849314932a8,0x499576157415727734,0x42af0292828c828aca,0x28d33a72af02af82af,0x426498528b5dcd4735,0xf481bc419f41818160,0xc23e0238422c020ac1,0x91028b0286025c8249,0x12ee92afc2af42a8c2,0xf478a6b0a0b09edcab,0x139d2452ad0a6ee113,0x54385371294b853e6d,0x8013fc27f021c85490,0x9d927cda275b15e95,0xaab0aaa36ff55cac1,0xa6593f9b44caba0ab9,0x84cac42ed92b0c2b08,0x532f2792900964e562,0x44eb7089fe151014de,0xcabb0aac29faaf8f9b,0x4ac70ac62914df3689,0x125bb0c9fa59393bb6,0x91c411682dab8fa4a7,0x78f2af42655704b984,0x271e1f2b2054a45159,0x16a0a544853814ebc3,0x15955a12e82a491c61,0x89a2b8f2918575cabc,0xef5ab1fdad3347eb50,0xc7abf7d6a57b5a2777,0xd854ac90529cc964c9,0x57c132ac0149239022,0xc552b2c2b28c7cb0f9,0x82e1e17ab2f1668d9,0x526b497b08e53ec8b7,0x2d1b3c592b24f8a4b1,0xc4b22e020bc79517e3,0x3f14982a4d692f811c,0x4f028acc151f50bb8b,0xac63a4a2b3c2b382b3,0xf53af74956996ec324,0xa4bf8891ce11742dab,0xa4fa94295f8a4f2bff,0xa50a96fa72ebc0a8e2,0xad0044c0525043a3a4,0x1195a6332b482b44c4,0x7312b58e928ad50ad4,0x368ad83e28a874d0ad,0xb83fa1e050bc44c153,0x11d0749445d841883f,0x33c133212fa2a47c9f,0x2141c13da13c613781,0xc82268a958c149a143,0x324ac83efb2b68e656,0xf05b575cadc0adb2ec,0x36712940260023a422,0x643d2750bd5978d3a,0x3d692fc11d47d917a1,0xb2159815907c5270a8,0x56e8ac24958e32a95,0x5be7deb562cfad456f,0xc100b043221d97619,0x716eced474feb50faa,0xe1e861dd9354acd0ac,0x6d056781f549a304ac,0xcbf37c2a875c9e5aa5,0xb54888e14fa79b44ee,0x9edcbf155c7887819,0x5f3683f4e55188cab1,0xacbbb0c92656598f55,0x6ce239d8475845f8b6,0x683c66d2b8f978b34,0x981093008ec2591801,0xb80c7e294428cc26b4,0xfac1974ac3ddd9a32,0x9884769f6460841a8f,0xf14a41468135a4c104,0x2dc98fae12ce3]) (by decide+kernel)
def stop_d_9:=((((stopd9_0 ++ stopd9_1) ++ (stopd9_2 ++ stopd9_3)) ++ ((stopd9_4 ++ stopd9_5) ++ (stopd9_6 ++ stopd9_7))) ++ (((stopd9_8 ++ stopd9_9) ++ (stopd9_10 ++ stopd9_11)) ++ ((stopd9_12 ++ stopd9_13) ++ (stopd9_14 ++ (stopd9_15 ++ stopd9_16)))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl9_0 stopl9_1) (LevelN_append stopl9_2 stopl9_3)) (LevelN_append (LevelN_append stopl9_4 stopl9_5) (LevelN_append stopl9_6 stopl9_7))) (LevelN_append (LevelN_append (LevelN_append stopl9_8 stopl9_9) (LevelN_append stopl9_10 stopl9_11)) (LevelN_append (LevelN_append stopl9_12 stopl9_13) (LevelN_append stopl9_14 (LevelN_append stopl9_15 stopl9_16)))))
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:668=stop_d_9.length:=by decide+kernel
abbrev stopL10:=LevelN true stop_T 10
theorem stopg10 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 9 302 302 668 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_9 Wp hs=true):stopL10 Wp:=levelStep_fast (nl:=668) (nx:=stop_x_9) hs stop_cfg stop_l_9 stop_n_9 rfl h
def stopd10_0:=stops 40 [0xe87fe03f8598fe307f,0x1fc25c7fb03f8d48ff,0x3f981fda0fe107f137,0x43fd21fc90feb07f2c,0x77003f8788fee87f1,0xff987f2371fc80ee0,0xf86a8fe16a3f9e1fd1,0x20e3fea1fc8bc7fa83,0x1ffc0fe1263f8428fe,0xf87f0b71fc8e47f0c1,0x21fe50fe]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl10_0:stopL10 stopd10_0:=stopg10 (stoph 1132 302 [0x8ce739d8dbc91b8c6a,0xc7baef0ee4654ee73a,0x8eca2739c8cb1739ce,0x9d8f2bbe30e48e9d2d,0x4eb7e248d758f5a273,0xbbd393346e77c589f1,0x4e87723736f89d8f87,0x87a7e3232739ce71ab,0x7474ee73b1e4e739ce,0x7bbd393346e739d8f8,0x93a0cded92ccc9d8f8,0xdb1d7b9ce739ce7389,0x2e739d7749e8a5a1df,0x923a7c75e48d2fabbe,0xde1dce763c934a2743,0xd0fafc7e2763e9d195,0x6aef8c3bbe4feaeeae,0xceeff1ee743fc5af50,0xcadd1232a759a8bbd9,0xbf2aa9ce73951a75dd,0x9ce8363c98da25b1db,0x64c3a2739ce739ce73,0x20b63ccda5cab13f96,0xd39373b1e8ca5b9927,0x3763dce977787723c7,0xd326c57ce87bb95392,0x96e65cec7cbbf62648,0xaf4e6f2b1e58f739ce,0x6d2ec577682891d391,0x368aaa71e8f1a739c6,0xce739c66d8fa36f162,0xe9a73d344e739ce739,0xf1b5dc9c9a7391ba9c,0xb2a33e9f6a45a9cec7,0x9ce72194c46c4e2768,0xb496d40344e739ce73,0x4519346b51cd47c520,0x56b6db10d450d1694f,0x989ca95b16b17b3db,0xce73926a739ce031bb,0x8f2739d777391d3939,0x8e8a5591da4d89d82d,0x448ca9e26a24ca9ce8,0x963cbaa8469d777433,0xd522f51852bd44c2ca,0x739cc6d62d0fd1cb47,0xc9da15a1d89ce739ce,0x91a9c8ca9c960a270b,0x5b6d89d8f22469d772,0x4a552af4bf50bd75b6,0x51e7482d235494526f,0xcb6db11f454517f46c,0xe71eb1fb20b50b51b6,0x7232739ce739ce739c,0x4a2ae8c4a36e8f4a87,0xb9cec7b8e59d5b6588,0x5d16544cfbac61d1d3,0xa4a9da9c8ed06dcec4,0xd4ebbcb74a05235c29,0x6b11d45ad19f47351f,0x3a9eef3c543a6b44b7,0x7ca6c2a83a739d8f27,0xa3ca90aa2bb929948d,0x56a1620a89aa3068db,0x7a2739ce73a6aa3166,0x48b52b548d8aaa4aa7,0xb11d453519b473d1fd,0x1b8d54d539ce73eb5c,0x951ec4bd163ca5e24d,0x8cbbbc39324654f8d3,0xd3e3c9c3a265b2ac5d,0x6d33b44e6491dde1d1,0x8a0a2e68e0a4a6adeb,0x73919638fa9aa85b7d,0xdac6deb8d23686aaba,0x654bda3928ffa45692,0x62abe9cdd53994ea9,0xbaef0f8dbe9c952762,0x739758a322b6c7b9ca,0x939c8e9ebfaf339d9a,0xf2ab1e9d8f2436bbc3,0x2948ac6dec65236f29,0xfa3028d8a3fe91aa4c,0x5dd1b9ce738bdb7d88,0xe3a42a925a4ee953a7,0xdce763cbd589aa3268,0x4d22144d59ac59c3dd,0x9bb1bb901450519f47,0x550ee2d3a9de3a7de9,0x8eca44e89ab94c0d32,0xad4d523220e8a3a34a,0x65d67162732d0f62d9,0xe8c9ce763dd0f772f,0xc9d8f2763c8ea3769d,0x9699c195f3a1eef4e8,0x9bd6d56f162568e4a6,0xee46e763e9d4da059,0x3d25d44d77a6fa9d4f,0xa66ec793945f51d748,0xd0536150eea780aa15,0x1a3ba90aa4c689af54,0xdaaddac42523227e8c,0x13763e1eeed6d32d5e,0x96da606a1dc9a464e7,0x6ce29a95446938a55e,0xe8c9d4f4e58f739cc5,0xdea16a8a691963e1ee,0xd28544d8ba6ca9c2a7,0x90f44ad5a945852a8d,0xd4e9ad1acae8b7bb43,0xfa991aa72c7c3b91b9,0xdaa41e921a522968a5,0x5dc9c3b38b9cc62da8,0xc61d92ee90aa77d80d,0x7474e4f1246ce07577,0xe87a7464ebbbaef8f8,0xb52d9ea7a2a1aac75e,0xbb985473d22349752a,0x9d925a1e5c4b6bf0ba,0xd3d350f0dd63af75dc,0x2a97d2ad4bbd31b4cf,0xbba3d7e1f58baee61d,0x42a9d55166f6879162,0x3e9d193aef8f272aec,0xc669f4a89ab1d7c396,0x93aa586982a6629aaa,0xf8cd5df133a8f4a47a,0x5dd059859fda1e85b5,0x2a2ba8faa51a2fdce7,0xaa79eb41a7e6a12a87,0x29b5a61a89ce73289d,0x94528b4b6531b58f6d,0x181465d19f46cd1ff4,0xea2668a0a27153458d,0x2d16d96ed6ef623688,0xb63f2db359ce7232a7,0x932b36b42b46b50b55,0x2f63164164364d62bb,0x23199ce]) (by decide+kernel)
def stopd10_1:=stops 3 [0xac3fb21fc2ec7f]
set_option maxHeartbeats 0 in
theorem stopl10_1:stopL10 stopd10_1:=stopg10 (stoph 131 337 [0xcf15960dd84c186192,0x616c8c877463c3b902,0xa8a85fe4b0bdc0ba02,0xcb0cfc261dd98f4619,0x39e15968f1f4e1c08a,0xec8a876e07705de1c,0xf81df011201de81de0,0x8618078207801f541d,0xf1036683c311878453,0xb1e1e281db01da9770,0x40061c05dc059023ea,0x7d0072006f006a406,0x740b680b40098c08f0,0xc480c000be00ba40b,0xc0d000cdc0cd80c78,0xe080db40d8c0d380d,0xd40e800e7c0e540e3c,0x401e398f0f180ed80e,0x1e290f77a7461e481e,0xea4b06f4260c40c97c,0x190b6c0b440a00c783,0x18f818092c2f902ea,0x37131e1a781a0819c,0x3c603a103960383]) (by decide+kernel)
def stop_d_10:=(stopd10_0 ++ stopd10_1)
theorem stop_l_10:stopL10 stop_d_10:=(LevelN_append stopl10_0 stopl10_1)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:43=stop_d_10.length:=by decide+kernel
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=43) (nx:=stop_x_10) (stoph 24 302 [0xe739ce71634e738c6a,0x4e739ce739ce739c]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12302516365513740608
def wit : Circuit := ⟨[⟨.and,[0,4]⟩,⟨.or,[1,3]⟩,⟨.not,[1]⟩,⟨.or,[5,7]⟩,⟨.and,[5,4]⟩,⟨.or,[2,10]⟩,⟨.or,[0,10]⟩,⟨.and,[12,7]⟩,⟨.not,[13]⟩,⟨.and,[9,14]⟩,⟨.and,[11,6]⟩,⟨.or,[11,8]⟩,⟨.or,[16,15]⟩,⟨.and,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 8) (p1 := 10) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127870__k14

theorem PEqualNP.Outside.V_meta_127870__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302516365513740608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302516365513740608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127870__k14.upper, PEqualNP.Outside.V_meta_127870__k14.lower⟩
