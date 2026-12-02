import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127837__k14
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
def A:=0xcccccccccccccccc
def C:=0xf0f0f0f0f0f0f0f0
def D:=0xff00ff00ff00ff00
def E:=0xaaaaaaaaaaaaaaaa
def F:=0xffffffff00000000
def G:=0xffff0000ffff0000
def H:=0xc0c0c0c0c0c0c0c0
def I:=0xff000000ff000000
def J:=0xf000f000f000f000
def K:=0xeaeaeaeaeaeaeaea
def M:=0x3030303030303030
def N:=0xc0c0c0c0c0c0c0c
def O:=0xff000000ff00
def P:=0x2a2a2a2a2a2a2a2a
def Q:=0xcccccccc
def R:=0xffffffffc0c0c0c0
def S:=0x3300330033003300
def U:=0x3c3c3c3c3c3c3c3c
def W:=0xf0f0f0f0
def X:=0xc8c8c8c8c8c8c8c8
def Y:=0xcc00cc00cc00cc00
def Z:=0xffffffffaaaaaaaa
def Aa:=0xfcfcfcfcfcfcfcfc
def Ab:=0xcccc0000cccc0000
def Ac:=0xc0c0c0c0
def Ad:=0x2222222222222222
def Ae:=0x3f003f003f003f00
def Af:=0xaaaaaaaafafafafa
def Ag:=0x8888888888888888
def Ah:=0xffffffffcccccccc
def Ai:=0xfcccfcccfcccfccc
def Aj:=0xff003000ff003000
def Ak:=0xcccccccc0c0c0c0c
def Al:=0xccc0ccc0ccc0ccc
def Am:=0xf000f000f000f00
def An:=0xc0f0c0f0c0f0c0f0
def Ao:=0xf0f0f0f0c0c0c0c0
def Ap:=0xeeeeeeeeeeeeeeee
def Aq:=0xccccccccc0c0c0c0
def Ar:=0xaa00aa00aa00aa00
def As:=0xc000c000c000c000
def At:=0x5555555544444444
def Au:=0x5050505050505050
def Av:=0xfafafafafafafafa
def Aw:=0xfffffffff0f0f0f0
def Ax:=0x4444444444444444
def Ay:=0xcfcf0000cfcf0000
def Az:=0xaaaaaaaa0a0a0a0a
def AA:=0xa0a0a0a0a0a0a0a
def AB:=0xff303030ff303030
def AC:=0xffffffff30303030
def AD:=0xaa00aa00aa00aa
def AE:=0xa0a0a0a0a0a0a0a0
def AF:=0xf0f0f0f030303030
def AG:=0xffff3030ffff3030
def AH:=0xffffffff0c0c0c0c
def AI:=0x30303030
def AJ:=0xaaaaaaaa88888888
def AK:=0xffffffff2a2a2a2a
def AL:=0xe0e0e0e0e0e0e0e0
def AM:=0xffffffff0a0a0a0a
def AN:=0xffffffffff003000
def AO:=0xf0f0f0f0c0c0c0c
def AP:=0x30f030f030f030f0
def AQ:=0xff000000ff0000
def AR:=0x3030f0f03030f0f0
def AS:=0x3232323232323232
def AT:=0xaaaaaaaa
def AU:=0xeeeeeeeeeaeaeaea
def AV:=0xffccff00ffccff00
def AW:=0xaaaaaaaaeaeaeaea
def AX:=0xccccccccfcfcfcfc
def AY:=0xf0f00000f0f00000
def AZ:=0xf8c8f8c8f8c8f8c8
def A0:=0x4040404040404040
def A1:=0xffffffff22222222
def A2:=0xfffffffff000f000
def A3:=0xffd5d5d5ff000000
def A4:=0xffffffff3c3c3c3c
def A5:=0x3c3c3c3c
def A6:=0xf000f000f000f0
def A7:=0x3300ff003300ff00
def A8:=0xe2e2e2e2e2e2e2e2
def A9:=0x4c4c4c4c4c4c4c4c
def Ba:=0x5500550055005500
def Bb:=0xcacacacacacacaca
def Bc:=0xf300f300f300f300
def Bd:=0x5555555504040404
def Be:=0x7070707070707070
def Bf:=0xd0d0d0d0d0d0d0d0
def Bg:=0xc4c4c4c4c4c4c4c4
def Bh:=0xecececececececec
def Bi:=0xf8f8f8f8f8f8f8f8
def Bj:=0xfcfcfcfc3c3c3c3c
def Bk:=0xfcfcfcfc
def Bl:=0x8080808080808080
def Bm:=0xcfcccfcccfcccfcc
def Bn:=0xffaaaaaaffaaaaaa
def Bo:=0xb0b0b0b0b0b0b0b0
def Bp:=0xc0ccc0ccc0ccc0cc
def Bq:=0xf888f888f888f888
def Br:=0xfff0fff0fff0fff0
def Bs:=0xf0f0f000f0f0f0
def Bt:=0xf0f00000f0f0000
def Bu:=0x3333333330303030
def Bv:=0xd5d5d5d500000000
def Bw:=0xfcdcfcdcfcdcfcdc
def Bx:=0xffaaffaaffaaffaa
def By:=0xfff0f0f0fff0f0f0
def Bz:=0xffffccccffffcccc
def BA:=0xffffffff33003300
def BB:=0xaaaaaa00aaaaaa
def BC:=0xaaa0aaa0aaa0aaa
def BD:=0x330033003f003f00
def BE:=0x3700370037003700
def BF:=0x44cc44cc44cc44cc
def BG:=0xaaaaaaaababababa
def BH:=0xbabababababababa
def BI:=0xcc000000cc000000
def BJ:=0xccccccccc000c000
def BK:=0xcececececececece
def BL:=0xddccddccddccddcc
def BM:=0xeecceecceecceecc
def BN:=0xf000ff00f000ff00
def BO:=0xf3c0f3c0f3c0f3c0
def BP:=0xc0c0c0c
def BQ:=0xccc0ccc
def BR:=0xff00ff00
def BS:=0xf00ff000f00ff00
def BT:=0xfff00000fff0000
def BU:=0x222222222a2a2a2a
def BV:=0x2aea2aea2aea2aea
def BW:=0x3333000033330000
def BX:=0x50f050f050f050f0
def BY:=0x8a8a8a8a8a8a8a8a
def BZ:=0x8c8c8c8c8c8c8c8c
def B0:=0xaaaaaaaa2a2a2a2a
def B1:=0xcfcfcfcfcf000000
def B2:=0xf0f0f0f0fcfcfcfc
def B3:=0xf2f2f2f2f2f2f2f2
def B4:=0xfaaafaaafaaafaaa
def B5:=0xfff00000fff00000
def B6:=0xffffffffcc00cc00
def B7:=0xc0c0c0c3c3c3c3c
def B8:=0x3c0c3c0c3c0c3c0c
def B9:=0x88cc88cc88cc88cc
def Ca:=0xffffffffc000c000
def Cb:=0xfffffffffcfcfcfc
def Cc:=0xc0f0c0f0
def Cd:=0xf0f00000f0f0
def Ce:=0xcccccc00cccccc
def Cf:=0xe0e0e0e0e0e0e0e
def Cg:=0xf0f0f0f3c3c3c3c
def Ch:=0x1010101010101010
def Ci:=0x2020202020202020
def Cj:=0x30f0f0f030f0f0f0
def Ck:=0x3f3f3f3f0c0c0c0c
def Cl:=0x6666666666666666
def Cm:=0xa0f0a0f0a0f0a0f0
def Cn:=0xaaaaaaaa8a8a8a8a
def Co:=0xcfc0cfc0cfc0cfc0
def Cp:=0xdcdcdcdcdcdcdcdc
def Cq:=0xf0ff0000f0ff0000
def Cr:=0xfc00fc00fc00fc00
def Cs:=0xff00f000ff003000
def Ct:=0xffaabaaaffaabaaa
def Cu:=0xfff0f0f0ff303030
def Cv:=0xffff0000ffff3030
def Cw:=0xffffff00ffffff00
def Cx:=0xffffffffff303030
def Cy:=0x33003300
def Cz:=0xf000f000
def CA:=0xaa8aaa00aa8aaa
def CB:=0xcc000000cc0000
def CC:=0xcc00cc00cc00cc
def CD:=0xeee0eee0eee0eee
def CE:=0x3000300030003000
def CF:=0x5555555555001000
def CG:=0x6a6a6a6a6a6a6a6a
def CH:=0xafafaaaaafafaaaa
def CI:=0xc0c00000c0c00000
def CJ:=0xc800c800c800c800
def CK:=0xc8fac8fac8fac8fa
def CL:=0xcc00cc00c000c000
def CM:=0xcc00cccccc00cccc
def CN:=0xcc0ccc0ccc0ccc0c
def CO:=0xcccccccc00cc00cc
def CP:=0xeaeaeaeac8c8c8c8
def CQ:=0xf0000000f0000000
def CR:=0xf030f0f0f030f0f0
def CS:=0xf0faf0faf0faf0fa
def CT:=0xf3f0f3f0f3f0f3f0
def CU:=0xf3f3f3f3c0c0c0c0
def CV:=0xf4f4f4f4f4f4f4f4
def CW:=0xfcccf000fcccf000
def CX:=0xfcfcccccfcfccccc
def CY:=0xff00ff00cc00cc00
def CZ:=0xff00ff00f000f000
def C0:=0xffffffff0f000f00
def C1:=0xc0ccc0cc
def C2:=0xcccc0000cccc
def C3:=0xf0c0f000f0c0f0
def C4:=0xccc0c0c0ccc0c0c
def C5:=0xf0000000f000000
def C6:=0x2a2a2a2a3a3a3a3a
def C7:=0x3000f0003000f000
def C8:=0x33ff000033ff0000
def C9:=0x3f00ff003f00ff00
def Da:=0x5555555514141414
def Db:=0xa000a000a000a000
def Dc:=0xa0a0aaaaa0a0aaaa
def Dd:=0xaaaa0000aaaa0000
def De:=0xaf00af00af00af00
def Df:=0xc0c0f0f0c0c0f0f0
def Dg:=0xc0f000f0c0f000f0
def Dh:=0xcc0c0c0ccc0c0c0c
def Di:=0xcccccccc0ccc0ccc
def Dj:=0xcccccccccc080808
def Dk:=0xccccccccffccffcc
def Dl:=0xccccffccccccffcc
def Dm:=0xccfc00f0ccfc00f0
def Dn:=0xcf000f00cf000f00
def Do:=0xcf00cf00cf00cf00
def Dp:=0xd0c0d0c0d0c0d0c0
def Dq:=0xea2aea2aea2aea2a
def Dr:=0xf000f0f0f000f0f0
def Ds:=0xf0c0f0c0f0c0f0c0
def Dt:=0xf0f0c0c0f0f0c0c0
def Du:=0xf0f0f0f0c000c000
def Dv:=0xf0f0f0f0c0f0c0f0
def Dw:=0xfcf0fcf0fcf0fcf0
def Dx:=0xff00ff000f000f00
def Dy:=0xff0f0000ff0f0000
def Dz:=0xff88b888ff88b888
def DA:=0xffaaff00ffaaff00
def DB:=0xffccfcccffccfccc
def DC:=0xffd5d5d5ffc0c0c0
def DD:=0xffff0000cfcf0000
def DE:=0xffffffff20202020
def DF:=0xffffffff3f003f00
def DG:=0xffffffffff2a2a2a
def DH:=0xaaaa0000aaaa
def DI:=0x8080800cccccc
def DJ:=0x20202000f0f0f0
def DK:=0xc0c0c000c0c0c0
def DL:=0xffff0000ffff00
def DM:=0x444044404440444
def DN:=0x8c808c808c808c8
def DO:=0xaea0aea0aea0aea
def DP:=0xc0ccccc0c0ccccc
def DQ:=0x1414141414141414
def DR:=0x222222222aaa2aaa
def DS:=0x22aa22aa22aa22aa
def DT:=0x22ea22ea22ea22ea
def DU:=0x303030303c3c3c3c
def DV:=0x3200320032003200
def DW:=0x33003300f300f300
def DX:=0x33003300f3c0f3c0
def DY:=0x3333333330003000
def DZ:=0x3838383838383838
def D0:=0x3a2a3a2a3a2a3a2a
def D1:=0x3a3a3a3a3a3a3a3a
def D2:=0x3b0a3b0a3b0a3b0a
def D3:=0x3f1515153f000000
def D4:=0x3f3f3f3f30303030
def D5:=0x4050405040504050
def D6:=0x5555000055550000
def D7:=0x5a5a5a5a5a5a5a5a
def D8:=0x5f005f005f005f00
def D9:=0x80a080a080a080a0
def Ea:=0x80c080c080c080c0
def Eb:=0x8800880088008800
def Ec:=0x8888888888cccccc
def Ed:=0xa0aaa0aaa0aaa0aa
def Ee:=0xa2a2a2a2a2a2a2a2
def Ef:=0xa8a8a8a8a8a8a8a8
def Eg:=0xaaaaaaaa2a0a2a0a
def Eh:=0xaaaaaaaaeafaeafa
def Ei:=0xb8b8b8b8b8b8b8b8
def Ej:=0xbebebebebebebebe
def Ek:=0xc0c0c0c0f0c0f0c0
def El:=0xc4c0c4c0c4c0c4c0
def Em:=0xcaeacaeacaeacaea
def En:=0xcc888888cc888888
def Eo:=0xcccccc00cccccc00
def Ep:=0xcccccccc3c3c3c3c
def Eq:=0xcccccccccc888888
def Er:=0xccccccccfcccfccc
def Es:=0xccffccffc0f0c0f0
def Et:=0xcfcfcfcfc000c000
def Eu:=0xcfcfcfcfc0c0c0c0
def Ev:=0xd500d500d500d500
def Ew:=0xd5c0d5c0d5c0d5c0
def Ex:=0xe222e222e222e222
def Ey:=0xeaeaeaeacacacaca
def Ez:=0xf000f000fcccfccc
def EA:=0xf030f030f030f030
def EB:=0xf0c0f000f0c0f000
def EC:=0xf0f0f0f000f000f0
def ED:=0xf0f0f0f03c3c3c3c
def EE:=0xf222f222f222f222
def EF:=0xf444f444f444f444
def EG:=0xf555f555f444f444
def EH:=0xf5f0f5f0f5f0f5f0
def EI:=0xfaf0faf0faf0faf0
def EJ:=0xfc0cfc0cfc0cfc0c
def EK:=0xfcccfcccf0c0f0c0
def EL:=0xff000f00ff000f00
def EM:=0xff00aa00ff00aa00
def EN:=0xff00f000ff00f000
def EO:=0xff00ff0033003300
def EP:=0xff00ff00c000c000
def EQ:=0xff00ffaaff00ffaa
def ER:=0xffccffccffccffcc
def ES:=0xffdcffdcffdcffdc
def ET:=0xfffff000fffff000
def EU:=0xfffff0f0ffff3030
def EV:=0xfffff0f0fffff0f0
def EW:=0xffffffffffaabaaa
def EX:=[A,C,D,G,F]
def EY:=[C,D,G,F]
def EZ:=[A,C,I,D,F]
def E0:=[A,C,D,G]
def E1:=[E,A,C,D]
def E2:=E::EX
def E3:=A::K::EY
def E4:=E::H::EX
def E5:=[A,C,I,F]
def E6:=[A,C,D,F]
def E7:=[A,D,G,F]
def E8:=[C,I,D,F]
def E9:=[C,D,G,F,Ah]
def Fa:=[A,C,D,G,F,R]
def Fb:=[Aa,D,G,F]
def Fc:=[A,J,C,I,F]
def Fd:=E::E0
def Fe:=[A,J,D,G,F]
def Ff:=A::J::EY
def Fg:=[A,K,D,G,F]
def Fh:=[D,G,F]
def Fi:=[H,A,J,I,F]
def Fj:=E::H::E7
def Fk:=[A,C,D,G,Z]
def Fl:=[A,C,D,G,F,Z]
def Fm:=E::H::EY
def Fn:=[E,A,C]
def Fo:=H::EX
def Fp:=K::EY
def Fq:=E::H::EZ
def Fr:=E::A::Ao::EY
def Fs:=[D,G,F,R]
def Ft:=A::Ap::EY
def Fu:=[Ay,C,D,F]
def Fv:=[A,C,D,AG,F]
def Fw:=A::K::E8
def Fx:=E::EZ
def Fy:=H::E3
def Fz:=A::C::Fb
def FA:=[A,C,I,D,G]
def FB:=[A,C,D,G,R]
def FC:=[C,D,G]
def FD:=[C,Ai,I,F]
def FE:=E::An::E5
def FF:=E::H::E6
def FG:=Ak::EX
def FH:=E::An::EX
def FI:=E::Y::EX
def FJ:=[E,Ab,A,C,D]
def FK:=[A,C,D,AB,F]
def FL:=[A,C,Aj,F]
def FM:=[K,C,I,F]
def FN:=E::H::Fe
def FO:=[A,K,J,I,F]
def FP:=Ai::Fh
def FQ:=E::E6
def FR:=[A,C,I,D]
def FT:=[D,G,F,Aw]
def FU:=[A,C,D,G,F,AH]
def FV:=[A,K,C,D,F]
def FW:=[A,C,D,G,F,A2]
def FX:=Aq::A::AU::EY
def FY:=A::E9
def FZ:=E::A::J::FC
def F0:=E::E7
def F1:=[H,A,K,J,D,G,F]
def F3:=[C,Aa,I,D,F]
def F4:=[A,C,Av,D,G,F]
def F5:=E::E5
def F6:=E::EY
def F7:=[Ab,C,D]
def F8:=[C,I,D,F,Ah]
def F9:=[C,D,G,AM]
def Ga:=[C,D,G,F,AC]
def Gb:=H::A::Fb
def Gc:=Aq::EX
def Gd:=Af::EX
def Ge:=J::Fh
def Gf:=[H,A,C,D,G,AK]
def Gg:=E::A::AF::EY
def Gh:=[A,C,D]
def Gi:=[A,C,D,G,AC]
def Gj:=E::H::Fa
def Gk:=[E,A,C,D,Br,G]
def Gl:=[A,J,I,F]
def Gm:=[A,J,C,D]
def Gn:=X::EY
def Go:=E::Fc
def Gp:=E::Ff
def Gq:=[A,C,D,G,Ah]
def Gr:=H::Fg
def Gs:=[C,I,D,F,R]
def Gt:=[A,C,I,D,Z]
def Gu:=M::E2
def Gv:=A::C::FT
def Gw:=[A,C,Av,I,D,F]
def Gx:=E::A::AY::FC
def Gy:=[C,I,F]
def Gz:=Az::EX
def GA:=E::A::Ao::Fh
def GB:=H::E7
def GC:=E::Fi
def GD:=[C,Ai,D,G,F]
def GE:=[A,C,D,G,A1]
def GF:=[A,C,I,D,F,Aw]
def GG:=[C,D,F]
def GH:=H::Fp
def GI:=K::Fh
def GJ:=[D,G,F,A4]
def GK:=E::H::E5
def GL:=H::A::K::Fb
def GM:=E::H::E8
def GN:=A::K::C::Fs
def GO:=E::A::Fu
def GP:=AX::EY
def GQ:=A::BN::FC
def GR:=[A,C,D,B5,G]
def GS:=E::As::Fo
def GT:=E::Bp::EX
def GU:=[A,C,D,F,Ah]
def GV:=A::AL::EY
def GW:=A::FM
def GX:=[A,K,C,D,G,AK]
def GY:=[C,D,G,F,B6]
def GZ:=Ar::Fn
def G0:=[C,Aj,AN]
def G1:=[D,AG,F]
def G2:=Al::E2
def G4:=[E,H,A,D]
def G5:=[E,H,J,I,F]
def G6:=E::Fk
def G7:=E::FG
def G8:=H::X::Fp
def G9:=E::Fz
def Ha:=A::C::B4::Fh
def Hb:=[E,A,C,I,D,By,G]
def Hc:=AZ::Fh
def Hd:=[A,C,D,G,A2]
def He:=AF::Fh
def Hf:=A::Ao::E8
def Hg:=BL::EY
def Hh:=At::EX
def Hi:=A::Ap::E8
def Hj:=A::Ao::E9
def Hk:=[A,C,D,Bx,G]
def Hl:=C::FP
def Hm:=U::F0
def Hn:=J::EY
def Ho:=C::Fb
def Hp:=Y::EX
def Hq:=[A,C]
def Hr:=[C,I,F,R]
def Hs:=[A,C,I,D,F,Z]
def Ht:=[D,AB,F]
def Hu:=[Ap,C]
def Hv:=E::FR
def Hw:=E::Y::F7
def Hx:=[Ai,I,F]
def Hy:=E::FL
def Hz:=Bj::Fh
def HA:=J::Gy
def HB:=N::E2
def HC:=S::F5
def HD:=H::E6
def HE:=H::EZ
def HF:=H::Fw
def HG:=E::X::EX
def HH:=A8::EY
def HI:=S::E2
def HJ:=[A,C,D,A3]
def HK:=[E,H,A,J,D,G,Z]
def HL:=[A,AY,C,D]
def HM:=[AZ,I,F]
def HN:=[E,A,D]
def HO:=E::FA
def HP:=E::Ab::E0
def HQ:=H::FO
def HR:=E::FK
def HS:=E::Ak::E5
def HT:=E::Fv
def HU:=K::Ge
def HV:=E::Fa
def HW:=A::Bm::EY
def HX:=[A,J,C,D,G,F,Z]
def HY:=C::Av::Fh
def HZ:=E::FY
def H0:=Ar::Hq
def H1:=[E,Y,Ab,C]
def H2:=[I,D,F]
def H3:=An::E5
def H4:=As::E3
def H5:=An::EX
def H6:=Bi::Fh
def H7:=Ax::E2
def H8:=[A,C,I,D,Bn]
def H9:=[E,H,A,J,I,Z]
def Ia:=[A,C,D,G,F,Ca]
def Ib:=[A,C,I,D,F,AH]
def Ic:=[C,D,G,F,BA]
def Id:=[A,C,D,G,F,C0]
def Ie:=E::Fu
def If:=E::E8
def Ig:=N::E::Gl
def Ih:=A::FD
def Ii:=A::F9
def Ij:=[C,Aj,Ct,F]
def Ik:=[C,Aj,F]
def Il:=H::X::GI
def Im:=U::F6
def In:=N::E::Fe
def Io:=H::FV
def Ip:=H::Fe
def Iq:=E::H::FB
def Ir:=P::Fo
def Is:=E::H::C::Fs
def It:=H::A::Fs
def Iu:=E::H::Gy
def Iv:=A::J::C::Fs
def Iw:=E::H::Fh
def Ix:=E::H::A::H2
def Iy:=E::H::Ge
def Iz:=O::FQ
def IA:=E::H::FY
def IB:=E::A::Ga
def IC:=E::Fl
def ID:=[A,C,D,By,G]
def IE:=[A,C,Cq,D,G]
def IF:=[C,CX,D,G]
def IG:=[A,J,D,G]
def IH:=[E,A,C,AB,F]
def II:=[A,C,D,F,R]
def IJ:=[A,J,C,I,F,Z]
def IK:=[D,G,F,AH]
def IL:=AQ::Fd
def IM:=Am::Fd
def IN:=[C,Ai,D,G]
def IP:=Bi::H2
def IQ:=Bq::Fh
def IR:=As::EX
def IS:=Ak::E6
def IT:=Ak::EZ
def IU:=[A,C,D,Cv,F]
def IV:=Aa::Fs
def IW:=AJ::EX
def IX:=Ak::EY
def IY:=Au::E2
def IZ:=Ao::EY
def I0:=E::Gm
def I1:=E::F7
def I2:=[J,I,F]
def I3:=K::GG
def I4:=U::Fj
def I5:=E::Gn
def I6:=[E,A,Ay,D,F]
def I7:=M::F6
def I8:=E::Gc
def I9:=E::Gb
def Ja:=A::GP
def Jb:=[N,E,A,C,Bc,D,G,F]
def Jc:=[D,G,F,Ah]
def Jd:=A::F8
def Je:=[E,A,C,Aa]
def Jf:=[A,Ap,C,D]
def Jg:=A::AU::Gy
def Jh:=[A,C,Bc,I,F]
def Ji:=[C,I,D,AM]
def Jj:=A::Ao::GG
def Jk:=A::AX::E8
def Jl:=A::Ap::GG
def Jm:=A::Dk::EY
def Jn:=A::Bf::EY
def Jo:=[E,A]
def Jp:=[E,H,A]
def Jq:=[A,CS,D,G]
def Jr:=[J,I,F,R]
def Js:=[C,D,G,F,Cb]
def Jt:=E::Y::Gh
def Ju:=Ar::E1
def Jv:=[A,C,I,D,Bn,G]
def Jw:=Bt::Fd
def Jx:=[E,A,C,EN,D,G]
def Jy:=[E,A,C,D,G,EV]
def Jz:=[E,A,C,D,G,Cw]
def JA:=J::FC
def JB:=[E,A,C,D,Dy,G]
def JC:=E::H::E0
def JD:=E::Y::E0
def JE:=E::A::G0
def JF:=C::Ht
def JG:=Ae::GW
def JH:=E::H::Hx
def JI:=[E,A,C,Aj,F,AC]
def JJ:=H::K::I2
def JK:=A::Hr
def JL:=A::J::Hr
def JM:=H::X::FM
def JN:=A::K::H2
def JO:=A::K::Fs
def JP:=K::E8
def JQ:=Al::Fm
def JR:=Ae::GK
def JS:=E::FB
def JT:=[Am,E,H,A,D,G,Z]
def JU:=E::H::Gt
def JV:=[E,H,A,Aa,D,G,R]
def JW:=O::P::HD
def JX:=At::E0
def JY:=Ae::E3
def JZ:=E::H::Fc
def J0:=[A,C,D,G,AH]
def J1:=E::H::FP
def J2:=A::GD
def J3:=[E,H,A,D,F]
def J4:=H::EY
def J5:=E::A::H2
def J6:=J::Fs
def J7:=BJ::EX
def J8:=A::Gs
def J9:=Af::EZ
def Ka:=Y::EY
def Kb:=CO::EX
def Kc:=C::GJ
def Kd:=C::G1
def Ke:=A::Fu
def Kf:=E::H::HH
def Kg:=A::He
def Kh:=B2::Fh
def Ki:=O::FF
def Kj:=Ae::E4
def Kk:=Am::Fj
def Kl:=Am::E2
def Km:=M::Fj
def Kn:=E::H::Fk
def Ko:=E::H::Ho
def Kp:=[E,A,C,B2,D,G,F]
def Kq:=E::H::Ff
def Kr:=N::M::F0
def Ks:=E::A::Hg
def Kt:=E::A::GY
def Ku:=Ag::E2
def Kv:=AE::E2
def Kw:=E::Gv
def Kx:=Bh::EY
def Ky:=A::K::Hn
def Kz:=E::Ft
def LJ:Nat:=7668058320836127338
def Oz:LN:=[0,1,2]
def YX:L N3:=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem K2:baseOK LJ Oz YX=true:=by decide+kernel
def YZ:L SliceD:=[]
theorem Ti:∀ s ∈ YZ, SliceProp true Oz LJ s:=fun _ h => by cases h
def ADR:L (Nat×L N3):=[]
def Pf:Tabs:=(ADR.map (mkCut true YZ),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem ACk:TabsP true Oz LJ Pf:=mkTabsP (cutsGood Ti (by decide+kernel)) (by decide+kernel)
def ACi:LN:=[2,8,32,64]
def ACj:LN:=[1,4,16,128]
def YW:=toC16 Pf.cuts
def YY:=toC16 (Pf.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem OA:DagCfg true Oz LJ YX Pf 0 0 15 4 4 16 4369 65535 ACi ACj YW YY:=mkDagCfg K2 ACk (by decide+kernel)
def Q7:L LN:=[[0,1,2,3,4]]
def OB:=[[E,H]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Y1:LevelN true LJ 1 OB:=levelStep_fast (nl:=0) (nx:=[]) (decHints Q7 0 []) OA (LevelN_nil true LJ 0) rfl rfl (by decide+kernel)
def Y6:=toC16 OB
theorem Y4:1=OB.length:=rfl
def OC:=[N::Jo,[M,E,C],[E,H],Jp,[E,H,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Y2:LevelN true LJ 2 OC:=levelStep_fast (nl:=1) (nx:=Y6) (decHints Q7 2 [0]) OA Y1 Y4 rfl (by decide+kernel)
def Y7:=toC16 OC
theorem Y5:5=OC.length:=rfl
def Y0:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Y3:LevelN true LJ 3 Y0:=levelStep_fast (nl:=5) (nx:=Y7) (decHints Q7 5 [0x10243]) OA Y2 Y5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem K4:LowN true Oz LJ 4:=lowSearch K2 Y3 (by decide+kernel)
def Mv:Nat:=3327647950551526958
def OD:LN:=[0,1,2]
def ZD:L N3:=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem Nb:baseOK Mv OD ZD=true:=by decide+kernel
def ZF:L SliceD:=[]
theorem UA:∀ s ∈ ZF, SliceProp true OD Mv s:=fun _ h => by cases h
def ADS:L (Nat×L N3):=[]
def Ps:Tabs:=(ADS.map (mkCut true ZF),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem ACH:TabsP true OD Mv Ps:=mkTabsP (cutsGood UA (by decide+kernel)) (by decide+kernel)
def ACF:LN:=[2,4,8,32]
def ACG:LN:=[1,16,64,128]
def ZC:=toC16 Ps.cuts
def ZE:=toC16 (Ps.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem ZG:DagCfg true OD Mv ZD Ps 0 0 15 4 4 16 4369 65535 ACF ACG ZC ZE:=mkDagCfg Nb ACH (by decide+kernel)
def ADT:L LN:=[]
def ZH:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ZI:LevelN true Mv 2 ZH:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADT 0 []) ZG (LevelN_nil true Mv 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Pr:LowN true OD Mv 3:=lowSearch Nb ZI (by decide+kernel)
def LO:Nat:=2170205185142300190
def OE:LN:=[0,1,2]
def AAe:L N3:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem La:baseOK LO OE AAe=true:=by decide+kernel
def AAg:L SliceD:=[]
theorem V5:∀ s ∈ AAg, SliceProp true OE LO s:=fun _ h => by cases h
def ADU:L (Nat×L N3):=[]
def PE:Tabs:=(ADU.map (mkCut true AAg),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem AC4:TabsP true OE LO PE:=mkTabsP (cutsGood V5 (by decide+kernel)) (by decide+kernel)
def AC2:LN:=[2,4,8,16]
def AC3:LN:=[1,32,64,128]
def AAd:=toC16 PE.cuts
def AAf:=toC16 (PE.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem OF:DagCfg true OE LO AAe PE 0 0 15 4 4 16 4369 65535 AC2 AC3 AAd AAf:=mkDagCfg La AC4 (by decide+kernel)
def Rs:L LN:=[[0,1,2,3,4]]
def OG:=[Hu]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAi:LevelN true LO 1 OG:=levelStep_fast (nl:=0) (nx:=[]) (decHints Rs 0 []) OF (LevelN_nil true LO 0) rfl rfl (by decide+kernel)
def AAn:=toC16 OG
theorem AAl:1=OG.length:=rfl
def OH:=[Ad::Hq,[Ax,E,C],E::Hu,A::Hu,Hu]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAj:LevelN true LO 2 OH:=levelStep_fast (nl:=1) (nx:=AAn) (decHints Rs 2 [0]) OF AAi AAl rfl (by decide+kernel)
def AAo:=toC16 OH
theorem AAm:5=OH.length:=rfl
def AAh:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAk:LevelN true LO 3 AAh:=levelStep_fast (nl:=5) (nx:=AAo) (decHints Rs 5 [0x10432]) OF AAj AAm rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem LI:LowN true OE LO 4:=lowSearch La AAk (by decide+kernel)
def LR:Nat:=10995706271387654296
def OI:LN:=[0,1,2]
def AAU:L N3:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem NC:baseOK LR OI AAU=true:=by decide+kernel
def AAW:L SliceD:=[]
theorem Yd:∀ s ∈ AAW, SliceProp true OI LR s:=fun _ h => by cases h
def ADV:L (Nat×L N3):=[]
def PS:Tabs:=(ADV.map (mkCut true AAW),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem ADt:TabsP true OI LR PS:=mkTabsP (cutsGood Yd (by decide+kernel)) (by decide+kernel)
def ADr:LN:=[8,16,128]
def ADs:LN:=[1,2,4,32,64]
def AAT:=toC16 PS.cuts
def AAV:=toC16 (PS.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem OJ:DagCfg true OI LR AAU PS 0 0 31 3 5 32 1057 32767 ADr ADs AAT AAV:=mkDagCfg NC ADt (by decide+kernel)
def R2:L LN:=[[0,1,2,3]]
def OK:=[[AS,E],[0x5454545454545454,A]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAY:LevelN true LR 1 OK:=levelStep_fast (nl:=0) (nx:=[]) (decHints R2 0 []) OJ (LevelN_nil true LR 0) rfl rfl (by decide+kernel)
def AA3:=toC16 OK
theorem AA1:2=OK.length:=rfl
def OL:=[M::Jo,Au::Jo,[E,A,Av],[E,A,Aa]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAZ:LevelN true LR 2 OL:=levelStep_fast (nl:=2) (nx:=AA3) (decHints R2 2 [16]) OJ AAY AA1 rfl (by decide+kernel)
def AA4:=toC16 OL
theorem AA2:4=OL.length:=rfl
def AAX:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AA0:LevelN true LR 3 AAX:=levelStep_fast (nl:=4) (nx:=AA4) (decHints R2 4 [786]) OJ AAZ AA2 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem PR:LowN true OI LR 4:=lowSearch NC AA0 (by decide+kernel)
def LS:Nat:=9114861777597660798
def OM:LN:=[0,1,2]
def ABc:L N3:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem L1:baseOK LS OM ABc=true:=by decide+kernel
def ABe:L SliceD:=[]
theorem YN:∀ s ∈ ABe, SliceProp true OM LS s:=fun _ h => by cases h
def ADW:L (Nat×L N3):=[]
def PV:Tabs:=(ADW.map (mkCut true ABe),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem ADB:TabsP true OM LS PV:=mkTabsP (cutsGood YN (by decide+kernel)) (by decide+kernel)
def ADz:LN:=[2,4,8,16,32,64]
def ADA:LN:=[1,128]
def ABb:=toC16 PV.cuts
def ABd:=toC16 (PV.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem ON:DagCfg true OM LS ABc PV 0 0 3 6 2 4 1365 4095 ADz ADA ABb ABd:=mkDagCfg L1 ADB (by decide+kernel)
def R8:L LN:=[[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14]]
def OO:=[Ag::Hu,BY::Hq,[BZ,E,C],[AE,A,Av],Ee::Hq,[E,Bo,A],[E,H,Aa],[E,Bg,C],[E,A,Bf],[E,A,B3],[E,A,CV],[E,BK,C],[E,Cp,C],0xaeaeaeaeaeaeaeae::Hq,BH::Hq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABg:LevelN true LS 2 OO:=levelStep_fast (nl:=0) (nx:=[]) (decHints R8 0 []) ON (LevelN_nil true LS 1) rfl rfl (by decide+kernel)
def ABl:=toC16 OO
theorem ABj:15=OO.length:=rfl
def OP:=[AA::Fn,N::Fn,Ad::Fn,M::Fn,Ax::Fn,Au::Fn,Ag::Fn,AE::Fn,E::H::Hq,E::A::Hu,[E,A,C,Av],Je]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABh:LevelN true LS 3 OP:=levelStep_fast (nl:=15) (nx:=ABl) (decHints R8 18 [0x41b6a33b8952b70b,0x210210]) ON ABg ABj rfl (by decide+kernel)
def ABm:=toC16 OP
theorem ABk:12=OP.length:=rfl
def ABf:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABi:LevelN true LS 4 ABf:=levelStep_fast (nl:=12) (nx:=ABm) (decHints R8 12 [0x130b860a75492]) ON ABh ABk rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem NI:LowN true OM LS 5:=lowSearch L1 ABi (by decide+kernel)
def LT:Nat:=7957419012188434030
def OQ:LN:=[0,1,2]
def ABo:L N3:=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem KL:baseOK LT OQ ABo=true:=by decide+kernel
def ABq:L SliceD:=[]
theorem YO:∀ s ∈ ABq, SliceProp true OQ LT s:=fun _ h => by cases h
def ADX:L (Nat×L N3):=[]
def PW:Tabs:=(ADX.map (mkCut true ABq),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem ADE:TabsP true OQ LT PW:=mkTabsP (cutsGood YO (by decide+kernel)) (by decide+kernel)
def ADC:LN:=[2,4,8,32,64]
def ADD:LN:=[1,16,128]
def ABn:=toC16 PW.cuts
def ABp:=toC16 (PW.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem OR:DagCfg true OQ LT ABo PW 0 0 7 5 3 8 4681 32767 ADC ADD ABn ABp:=mkDagCfg KL ADE (by decide+kernel)
def R9:L LN:=[[0,1,2,3]]
def OS:=[[Ee,A],[E,Bg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABs:LevelN true LT 1 OS:=levelStep_fast (nl:=0) (nx:=[]) (decHints R9 0 []) OR (LevelN_nil true LT 0) rfl rfl (by decide+kernel)
def ABx:=toC16 OS
theorem ABv:2=OS.length:=rfl
def OT:=[AA::Jo,N::Jo,AE::Jo,Jp]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABt:LevelN true LT 2 OT:=levelStep_fast (nl:=2) (nx:=ABx) (decHints R9 2 [1]) OR ABs ABv rfl (by decide+kernel)
def ABy:=toC16 OT
theorem ABw:4=OT.length:=rfl
def ABr:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABu:LevelN true LT 3 ABr:=levelStep_fast (nl:=4) (nx:=ABy) (decHints R9 4 [0x1302]) OR ABt ABw rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem KP:LowN true OQ LT 4:=lowSearch KL ABu (by decide+kernel)
def LV:Nat:=1880844493789993498
def OU:LN:=[0,1,2]
def ABA:L N3:=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem Lf:baseOK LV OU ABA=true:=by decide+kernel
def ABC:L SliceD:=[]
theorem YP:∀ s ∈ ABC, SliceProp true OU LV s:=fun _ h => by cases h
def ADY:L (Nat×L N3):=[]
def PX:Tabs:=(ADY.map (mkCut true ABC),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem ADH:TabsP true OU LV PX:=mkTabsP (cutsGood YP (by decide+kernel)) (by decide+kernel)
def ADF:LN:=[2,8,16]
def ADG:LN:=[1,4,32,64,128]
def ABz:=toC16 PX.cuts
def ABB:=toC16 (PX.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem OV:DagCfg true OU LV ABA PX 0 0 31 3 5 32 1057 32767 ADF ADG ABz ABB:=mkDagCfg Lf ADH (by decide+kernel)
def Sa:L LN:=[[0,1,2,3]]
def OW:=[[E,Bo],[K,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABE:LevelN true LV 1 OW:=levelStep_fast (nl:=0) (nx:=[]) (decHints Sa 0 []) OV (LevelN_nil true LV 0) rfl rfl (by decide+kernel)
def ABJ:=toC16 OW
theorem ABH:2=OW.length:=rfl
def OX:=[[M,E,C],[Ax,E,C],[E,H,C],E::Hu]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABF:LevelN true LV 2 OX:=levelStep_fast (nl:=2) (nx:=ABJ) (decHints Sa 2 [16]) OV ABE ABH rfl (by decide+kernel)
def ABK:=toC16 OX
theorem ABI:4=OX.length:=rfl
def ABD:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABG:LevelN true LV 3 ABD:=levelStep_fast (nl:=4) (nx:=ABK) (decHints Sa 4 [531]) OV ABF ABI rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem LU:LowN true OU LV 4:=lowSearch Lf ABG (by decide+kernel)
def Mw:Nat:=12442509728149187756
def OY:LN:=[0,1,2]
def ABM:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem K5:baseOK Mw OY ABM=true:=by decide+kernel
def ABO:L SliceD:=[]
theorem YQ:∀ s ∈ ABO, SliceProp true OY Mw s:=fun _ h => by cases h
def ADZ:L (Nat×L N3):=[]
def PY:Tabs:=(ADZ.map (mkCut true ABO),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem ADK:TabsP true OY Mw PY:=mkTabsP (cutsGood YQ (by decide+kernel)) (by decide+kernel)
def ADI:LN:=[4,8,32,128]
def ADJ:LN:=[1,2,16,64]
def ABL:=toC16 PY.cuts
def ABN:=toC16 (PY.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem ABP:DagCfg true OY Mw ABM PY 0 0 15 4 4 16 4369 65535 ADI ADJ ABL ABN:=mkDagCfg K5 ADK (by decide+kernel)
def AD0:L LN:=[]
def ABQ:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABR:LevelN true Mw 2 ABQ:=levelStep_fast (nl:=0) (nx:=[]) (decHints AD0 0 []) ABP (LevelN_nil true Mw 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Lg:LowN true OY Mw 3:=lowSearch K5 ABR (by decide+kernel)
def LW:Nat:=3182967604875373612
def O0:LN:=[0,1,2]
def ABT:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem OZ:baseOK LW O0 ABT=true:=by decide+kernel
def ABV:L SliceD:=[]
theorem YR:∀ s ∈ ABV, SliceProp true O0 LW s:=fun _ h => by cases h
def AD1:L (Nat×L N3):=[]
def PZ:Tabs:=(AD1.map (mkCut true ABV),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem ADN:TabsP true O0 LW PZ:=mkTabsP (cutsGood YR (by decide+kernel)) (by decide+kernel)
def ADL:LN:=[4,8,32]
def ADM:LN:=[1,2,16,64,128]
def ABS:=toC16 PZ.cuts
def ABU:=toC16 (PZ.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem O1:DagCfg true O0 LW ABT PZ 0 0 31 3 5 32 1057 32767 ADL ADM ABS ABU:=mkDagCfg OZ ADN (by decide+kernel)
def Sc:L LN:=[[0,1,2,3]]
def O2:=[[A,AL],[Cp,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABX:LevelN true LW 1 O2:=levelStep_fast (nl:=0) (nx:=[]) (decHints Sc 0 []) O1 (LevelN_nil true LW 0) rfl rfl (by decide+kernel)
def AB2:=toC16 O2
theorem AB0:2=O2.length:=rfl
def O3:=[Ad::Hq,Au::Hq,AE::Hq,A::Hu]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABY:LevelN true LW 2 O3:=levelStep_fast (nl:=2) (nx:=AB2) (decHints Sc 2 [1]) O1 ABX AB0 rfl (by decide+kernel)
def AB3:=toC16 O3
theorem AB1:4=O3.length:=rfl
def ABW:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABZ:LevelN true LW 3 ABW:=levelStep_fast (nl:=4) (nx:=AB3) (decHints Sc 4 [0x1203]) O1 ABY AB1 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Sb:LowN true O0 LW 4:=lowSearch OZ ABZ (by decide+kernel)
def LX:Nat:=4485090715960753726
def O4:LN:=[0,1,2]
def AB5:L N3:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem KR:baseOK LX O4 AB5=true:=by decide+kernel
def AB7:L SliceD:=[]
theorem YS:∀ s ∈ AB7, SliceProp true O4 LX s:=fun _ h => by cases h
def AD2:L (Nat×L N3):=[]
def P0:Tabs:=(AD2.map (mkCut true AB7),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem ADQ:TabsP true O4 LX P0:=mkTabsP (cutsGood YS (by decide+kernel)) (by decide+kernel)
def ADO:LN:=[2,4,8,16,32]
def ADP:LN:=[1,64,128]
def AB4:=toC16 P0.cuts
def AB6:=toC16 (P0.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem O5:DagCfg true O4 LX AB5 P0 0 0 7 5 3 8 4681 32767 ADO ADP AB4 AB6:=mkDagCfg KR ADQ (by decide+kernel)
def Sd:L LN:=[[0,1,2,3]]
def O6:=[[A,B3],[BK,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AB9:LevelN true LX 1 O6:=levelStep_fast (nl:=0) (nx:=[]) (decHints Sd 0 []) O5 (LevelN_nil true LX 0) rfl rfl (by decide+kernel)
def ACe:=toC16 O6
theorem ACc:2=O6.length:=rfl
def O7:=[AA::Hq,Ad::Hq,A::Hu,[A,C,Av]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ACa:LevelN true LX 2 O7:=levelStep_fast (nl:=2) (nx:=ACe) (decHints Sd 2 [1]) O5 AB9 ACc rfl (by decide+kernel)
def ACf:=toC16 O7
theorem ACd:4=O7.length:=rfl
def AB8:=[Fn]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ACb:LevelN true LX 3 AB8:=levelStep_fast (nl:=4) (nx:=ACf) (decHints Sd 4 [786]) O5 ACa ACd rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem KT:LowN true O4 LX 4:=lowSearch KR ACb (by decide+kernel)
def Lk:Nat:=1943895850660535034
def L3:LN:=[0,1,2,3]
def Sz:L N3:=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem ME:baseOK Lk L3 Sz=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem To:SliceProp true L3 Lk (3689348814741910323,4,[0,2,3],false):=mkSlice (w:=0) ME KL KP (by decide+kernel)
def Pg:L SliceD:=[(3689348814741910323,4,[0,2,3],false)]
theorem Q8:∀ s ∈ Pg,SliceProp true L3 Lk s:=fun s h=>by unfold Pg at h;rcases List.mem_cons.mp h with rfl|h;exact To;cases h
def ACl:L (Nat×L N3):=[(0,[])]
def NJ:Tabs:=(ACl.map (mkCut true Pg),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem Za:TabsP true L3 Lk NJ:=mkTabsP (cutsGood Q8 (by decide+kernel)) (by decide+kernel)
def Y8:LN:=[2,8,16,32,64,128,512,2048,4096]
def Y9:LN:=[1,4,256,1024,8192,16384,32768]
def Tj:=toC16 NJ.cuts
def Tk:=toC16 (NJ.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Tl:DagCfg true L3 Lk Sz NJ 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) Y8 Y9 Tj Tk:=mkDagCfg ME Za (by decide+kernel)
def ACm:L LN:=[[0]]
def Tm:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Tn:LevelN true Lk 4 Tm:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACm 2 [0x5e0]) Tl (LevelN_nil true Lk 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SA:LowN true L3 Lk 5:=lowSearch ME Tn (by decide+kernel)
def LK:Nat:=16918030148870662856
def MF:LN:=[0,1,2,3]
def SB:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem NK:baseOK LK MF SB=true:=by decide+kernel
def SD:L SliceD:=[]
theorem Q9:∀ s ∈ SD, SliceProp true MF LK s:=fun _ h => by cases h
def ACn:L (Nat×L N3):=[]
def NL:Tabs:=(ACn.map (mkCut true SD),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem Zd:TabsP true MF LK NL:=mkTabsP (cutsGood Q9 (by decide+kernel)) (by decide+kernel)
def Zb:LN:=[8,64,128,512,2048,8192,16384,32768]
def Zc:LN:=[1,2,4,16,32,256,1024,4096]
def Tq:=toC16 NL.cuts
def Tr:=toC16 (NL.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Ts:DagCfg true MF LK SB NL 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) Zb Zc Tq Tr:=mkDagCfg NK Zd (by decide+kernel)
def ACo:L LN:=[]
def Tt:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Tu:LevelN true LK 3 Tt:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACo 0 []) Ts (LevelN_nil true LK 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SC:LowN true MF LK 4:=lowSearch NK Tu (by decide+kernel)
def Ll:Nat:=574217714356717560
def L4:LN:=[0,1,2,3]
def SE:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem NM:baseOK Ll L4 SE=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem TA:SliceProp true L4 Ll (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) NM La LI (by decide+kernel)
def Ph:L SliceD:=[(12297829382473034410,4,[1,2,3],false)]
theorem Ra:∀ s ∈ Ph,SliceProp true L4 Ll s:=fun s h=>by unfold Ph at h;rcases List.mem_cons.mp h with rfl|h;exact TA;cases h
def ACp:L (Nat×L N3):=[(0,[])]
def NN:Tabs:=(ACp.map (mkCut true Ph),[],[[]],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem Zg:TabsP true L4 Ll NN:=mkTabsP (cutsGood Ra (by decide+kernel)) (by decide+kernel)
def Ze:LN:=[8,16,32,64,128,256,512,1024]
def Zf:LN:=[1,2,4,2048,4096,8192,16384,32768]
def Tv:=toC16 NN.cuts
def Tw:=toC16 (NN.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Tx:DagCfg true L4 Ll SE NN 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) Ze Zf Tv Tw:=mkDagCfg NM Zg (by decide+kernel)
def ACr:L LN:=[[0]]
def Ty:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Tz:LevelN true Ll 4 Ty:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACr 2 [0x6e0]) Tx (LevelN_nil true Ll 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACq:LowN true L4 Ll 5:=lowSearch NM Tz (by decide+kernel)
def KV:Nat:=4462009415677787628
def K7:LN:=[0,1,2,3]
def SF:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem K6:baseOK KV K7 SF=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem TL:SliceProp true K7 KV (6148914691236517205,4,[1,3,2],false):=mkSlice (w:=0) K6 KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem TM:SliceProp true K7 KV (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) K6 KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem TN:SliceProp true K7 KV (17361641481138401520,4,[0,1,3],false):=mkSlice (w:=4) K6 KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem TO:SliceProp true K7 KV (18374966859414961920,4,[1,2,0],true):=mkSlice (w:=8) K6 NC PR (by decide+kernel)
set_option maxHeartbeats 0 in
theorem TP:SliceProp true K7 KV (3689348814741910323,3,[2,3,0],false):=mkSlice (w:=0) K6 K5 Lg (by decide+kernel)
def Pj:L SliceD:=[(6148914691236517205,4,[1,3,2],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[1,2,0],true),(3689348814741910323,3,[2,3,0],false)]
theorem Rb:∀ s ∈ Pj,SliceProp true K7 KV s:=fun s h=>by unfold Pj at h;rcases List.mem_cons.mp h with rfl|h;exact TL;rcases List.mem_cons.mp h with rfl|h;exact TM;rcases List.mem_cons.mp h with rfl|h;exact TN;rcases List.mem_cons.mp h with rfl|h;exact TO;rcases List.mem_cons.mp h with rfl|h;exact TP;cases h
def ACs:L (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(4,[]),(3,[]),(2,[(1,0,1)]),(2,[(2,0,1)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(0,[(0,0,2)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(1,[(0,1,2)])]
def NP:Tabs:=(ACs.map (mkCut true Pj),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
set_option maxHeartbeats 0 in
theorem Zj:TabsP true K7 KV NP:=mkTabsP (cutsGood Rb (by decide+kernel)) (by decide+kernel)
def Zh:LN:=[4,8,32,64,128,256,1024,2048,4096,8192]
def Zi:LN:=[1,2,16,512,16384,32768]
def TB:=toC16 NP.cuts
def TC:=toC16 (NP.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem L5:DagCfg true K7 KV SF NP 13 13 63 10 6 64 18300341342965825 1152921504606846975 Zh Zi TB TC:=mkDagCfg K6 Zj (by decide+kernel)
def NO:L LN:=[[0,3,1,2,4,14,17,5,6,13,15,16,18,19,7,8],[21,22,27,9,10,11,12,20,23,24,25,26,28]]
def M5:=[CD::Gh,[A,C,EE,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem TE:LevelN true KV 3 M5:=levelStep_fast (nl:=0) (nx:=[]) (decHints NO 0 []) L5 (LevelN_nil true KV 2) rfl rfl (by decide+kernel)
def TQ:=toC16 M5
theorem TI:2=M5.length:=rfl
def M6:=[BC::Gm,Ad::M::Gh,Ad::S::Gh,Ad::Gm,CE::E1,[M,E,A,J,D],M::Jf,AP::E1,[S,E,A,J,C],S::Jf,Ae::E1,E::An::Gh,[E,A,Do,C,D],[E,A,C,Ai,D],[A,Ap,J,C,D],[A,J,C,B4,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem TF:LevelN true KV 4 M6:=levelStep_fast (nl:=2) (nx:=TQ) (decHints NO 12 [0x92023102052]) L5 TE TI rfl (by decide+kernel)
def TR:=toC16 M6
theorem TJ:16=M6.length:=rfl
def M7:=[Ad::Gh,M::E1,S::E1,E::H::Gh,Jt,I0,Jf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem TG:LevelN true KV 5 M7:=levelStep_fast (nl:=16) (nx:=TR) (decHints NO 144 [0xba14b151817e0200,0x4463133022084b80,0x22031b0e3152bfb,0x4141a6b11eb33644,0x38b112010212045b,0x12010e3db141310e,0xb330e1ab41120102,0x21c200b7b114141c,0x3610c1bb439b2090,0x710e0342e345b41b,0xb77b7e26b13b12b1,115]) L5 TF TJ rfl (by decide+kernel)
def TS:=toC16 M7
theorem TK:7=M7.length:=rfl
def TD:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem TH:LevelN true KV 6 TD:=levelStep_fast (nl:=7) (nx:=TS) (decHints NO 26 [0xb202020202902b20,0x3431ba4465330]) L5 TG TK rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Pi:LowN true K7 KV 7:=lowSearch K6 TH (by decide+kernel)
def Lm:Nat:=2304189318492200954
def L6:LN:=[0,1,2,3]
def SG:L N3:=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem MG:baseOK Lm L6 SG=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem TY:SliceProp true L6 Lm (3689348814741910323,5,[0,2,3],false):=mkSlice (w:=0) MG L1 NI (by decide+kernel)
def Pk:L SliceD:=[(3689348814741910323,5,[0,2,3],false)]
theorem Rc:∀ s ∈ Pk,SliceProp true L6 Lm s:=fun s h=>by unfold Pk at h;rcases List.mem_cons.mp h with rfl|h;exact TY;cases h
def ACt:L (Nat×L N3):=[(0,[])]
def NQ:Tabs:=(ACt.map (mkCut true Pk),[],[[]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem Zm:TabsP true L6 Lm NQ:=mkTabsP (cutsGood Rc (by decide+kernel)) (by decide+kernel)
def Zk:LN:=[2,8,16,32,64,128,256,512,1024,2048,4096]
def Zl:LN:=[1,4,8192,16384,32768]
def TT:=toC16 NQ.cuts
def TU:=toC16 (NQ.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem TV:DagCfg true L6 Lm SG NQ 1 1 31 11 5 32 1162219258676257 36028797018963967 Zk Zl TT TU:=mkDagCfg MG Zm (by decide+kernel)
def ACu:L LN:=[[0]]
def TW:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem TX:LevelN true Lm 5 TW:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACu 2 [0xcfe0]) TV (LevelN_nil true Lm 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SH:LowN true L6 Lm 6:=lowSearch MG TX (by decide+kernel)
def Ln:Nat:=11004713608083445944
def L7:LN:=[0,1,2,3]
def SI:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem MH:baseOK Ln L7 SI=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem T4:SliceProp true L7 Ln (17361641481138401520,4,[3,1,0],true):=mkSlice (w:=4) MH OZ Sb (by decide+kernel)
def Pl:L SliceD:=[(17361641481138401520,4,[3,1,0],true)]
theorem Rd:∀ s ∈ Pl,SliceProp true L7 Ln s:=fun s h=>by unfold Pl at h;rcases List.mem_cons.mp h with rfl|h;exact T4;cases h
def ACv:L (Nat×L N3):=[(0,[])]
def NR:Tabs:=(ACv.map (mkCut true Pl),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem Zp:TabsP true L7 Ln NR:=mkTabsP (cutsGood Rd (by decide+kernel)) (by decide+kernel)
def Zn:LN:=[8,16,32,128,2048,4096,32768]
def Zo:LN:=[1,2,4,64,256,512,1024,8192,16384]
def TZ:=toC16 NR.cuts
def T0:=toC16 (NR.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem T1:DagCfg true L7 Ln SI NR 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) Zn Zo TZ T0:=mkDagCfg MH Zp (by decide+kernel)
def ACw:L LN:=[[0]]
def T2:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem T3:LevelN true Ln 4 T2:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACw 2 [0x5e0]) T1 (LevelN_nil true Ln 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SJ:LowN true L7 Ln 5:=lowSearch MH T3 (by decide+kernel)
def Lo:Nat:=4538571777592016636
def L8:LN:=[0,1,2,3]
def SK:L N3:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem MI:baseOK Lo L8 SK=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Ua:SliceProp true L8 Lo (12297829382473034410,5,[1,2,3],false):=mkSlice (w:=1) MI L1 NI (by decide+kernel)
def Pm:L SliceD:=[(12297829382473034410,5,[1,2,3],false)]
theorem Re:∀ s ∈ Pm,SliceProp true L8 Lo s:=fun s h=>by unfold Pm at h;rcases List.mem_cons.mp h with rfl|h;exact Ua;cases h
def ACx:L (Nat×L N3):=[(0,[])]
def NS:Tabs:=(ACx.map (mkCut true Pm),[],[[]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem Zs:TabsP true L8 Lo NS:=mkTabsP (cutsGood Re (by decide+kernel)) (by decide+kernel)
def Zq:LN:=[4,8,16,32,64,128,512,1024,2048,4096,8192]
def Zr:LN:=[1,2,256,16384,32768]
def T5:=toC16 NS.cuts
def T6:=toC16 (NS.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem T7:DagCfg true L8 Lo SK NS 1 1 31 11 5 32 1162219258676257 36028797018963967 Zq Zr T5 T6:=mkDagCfg MI Zs (by decide+kernel)
def ACy:L LN:=[[0]]
def T8:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem T9:LevelN true Lo 5 T8:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACy 2 [0xcfe0]) T7 (LevelN_nil true Lo 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SL:LowN true L8 Lo 6:=lowSearch MI T9 (by decide+kernel)
def Lp:Nat:=790393795055717112
def L9:LN:=[0,1,2,3]
def SM:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem MJ:baseOK Lp L9 SM=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Ug:SliceProp true L9 Lp (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) MJ KR KT (by decide+kernel)
def Pn:L SliceD:=[(12297829382473034410,4,[1,2,3],false)]
theorem Rf:∀ s ∈ Pn,SliceProp true L9 Lp s:=fun s h=>by unfold Pn at h;rcases List.mem_cons.mp h with rfl|h;exact Ug;cases h
def ACz:L (Nat×L N3):=[(0,[])]
def NT:Tabs:=(ACz.map (mkCut true Pn),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem Zv:TabsP true L9 Lp NT:=mkTabsP (cutsGood Rf (by decide+kernel)) (by decide+kernel)
def Zt:LN:=[8,16,32,64,128,512,2048]
def Zu:LN:=[1,2,4,256,1024,4096,8192,16384,32768]
def Ub:=toC16 NT.cuts
def Uc:=toC16 (NT.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Ud:DagCfg true L9 Lp SM NT 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) Zt Zu Ub Uc:=mkDagCfg MJ Zv (by decide+kernel)
def ACA:L LN:=[[0]]
def Ue:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Uf:LevelN true Lp 4 Ue:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACA 2 [0x5e0]) Ud (LevelN_nil true Lp 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SN:LowN true L9 Lp 5:=lowSearch MJ Uf (by decide+kernel)
def KZ:Nat:=574780672900204538
def Lq:LN:=[0,1,2,3]
def SO:L N3:=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem Ma:baseOK KZ Lq SO=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Up:SliceProp true Lq KZ (3689348814741910323,4,[0,2,3],false):=mkSlice (w:=0) Ma KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Uq:SliceProp true Lq KZ (14757395258967641292,4,[0,2,3],false):=mkSlice (w:=2) Ma La LI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Ur:SliceProp true Lq KZ (1085102592571150095,4,[0,3,1],false):=mkSlice (w:=0) Ma KL KP (by decide+kernel)
def Pp:L SliceD:=[(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false)]
theorem Rg:∀ s ∈ Pp,SliceProp true Lq KZ s:=fun s h=>by unfold Pp at h;rcases List.mem_cons.mp h with rfl|h;exact Up;rcases List.mem_cons.mp h with rfl|h;exact Uq;rcases List.mem_cons.mp h with rfl|h;exact Ur;cases h
def ACB:L (Nat×L N3):=[(0,[]),(2,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,3,1)])]
def NU:Tabs:=(ACB.map (mkCut true Pp),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem Zy:TabsP true Lq KZ NU:=mkTabsP (cutsGood Rg (by decide+kernel)) (by decide+kernel)
def Zw:LN:=[2,8,16,32,64,128,256,512,1024]
def Zx:LN:=[1,4,2048,4096,8192,16384,32768]
def Uh:=toC16 NU.cuts
def Ui:=toC16 (NU.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem M8:DagCfg true Lq KZ SO NU 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) Zw Zx Uh Ui:=mkDagCfg Ma Zy (by decide+kernel)
def Po:L LN:=[[0,1,2,6,3,4,5,7,8,9]]
def M9:=[[E,A,CS,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Uk:LevelN true KZ 3 M9:=levelStep_fast (nl:=0) (nx:=[]) (decHints Po 1 [6]) M8 (LevelN_nil true KZ 2) rfl rfl (by decide+kernel)
def Us:=toC16 M9
theorem Un:1=M9.length:=rfl
def Na:=[AD::E1,Ba::E1,Ju,[E,A,C,D,Bx]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ul:LevelN true KZ 4 Na:=levelStep_fast (nl:=1) (nx:=Us) (decHints Po 12 [0x204200251302]) M8 Uk Un rfl (by decide+kernel)
def Ut:=toC16 Na
theorem Uo:4=Na.length:=rfl
def Uj:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Um:LevelN true KZ 5 Uj:=levelStep_fast (nl:=4) (nx:=Ut) (decHints Po 18 [0x10073983e1021e0,0x1e125e]) M8 Ul Uo rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACC:LowN true Lq KZ 6:=lowSearch Ma Um (by decide+kernel)
def Lr:Nat:=3237011625050123500
def Mb:LN:=[0,1,2,3]
def SP:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem MK:baseOK Lr Mb SP=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Uz:SliceProp true Mb Lr (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) MK KL KP (by decide+kernel)
def Pq:L SliceD:=[(12297829382473034410,4,[1,2,3],false)]
theorem Rh:∀ s ∈ Pq,SliceProp true Mb Lr s:=fun s h=>by unfold Pq at h;rcases List.mem_cons.mp h with rfl|h;exact Uz;cases h
def ACD:L (Nat×L N3):=[(0,[])]
def NV:Tabs:=(ACD.map (mkCut true Pq),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem ZB:TabsP true Mb Lr NV:=mkTabsP (cutsGood Rh (by decide+kernel)) (by decide+kernel)
def Zz:LN:=[4,8,32,64,128,1024,2048,8192]
def ZA:LN:=[1,2,16,256,512,4096,16384,32768]
def Uu:=toC16 NV.cuts
def Uv:=toC16 (NV.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Uw:DagCfg true Mb Lr SP NV 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) Zz ZA Uu Uv:=mkDagCfg MK ZB (by decide+kernel)
def ACE:L LN:=[[0]]
def Ux:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Uy:LevelN true Lr 4 Ux:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACE 2 [0x5e0]) Uw (LevelN_nil true Lr 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SQ:LowN true Mb Lr 5:=lowSearch MK Uy (by decide+kernel)
def KW:Nat:=1925318218725464760
def K8:LN:=[0,1,2,3]
def SR:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem K3:baseOK KW K8 SR=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem UL:SliceProp true K8 KW (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) K3 KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UM:SliceProp true K8 KW (3689348814741910323,4,[2,0,3],false):=mkSlice (w:=0) K3 K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UN:SliceProp true K8 KW (18374966859414961920,4,[0,1,2],false):=mkSlice (w:=8) K3 Lf LU (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UO:SliceProp true K8 KW (17361641481138401520,3,[3,1,0],true):=mkSlice (w:=4) K3 K5 Lg (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UP:SliceProp true K8 KW (71777214294589695,3,[0,2,1],false):=mkSlice (w:=0) K3 K5 Lg (by decide+kernel)
def Pt:L SliceD:=[(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,0,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true),(71777214294589695,3,[0,2,1],false)]
theorem Ri:∀ s ∈ Pt,SliceProp true K8 KW s:=fun s h=>by unfold Pt at h;rcases List.mem_cons.mp h with rfl|h;exact UL;rcases List.mem_cons.mp h with rfl|h;exact UM;rcases List.mem_cons.mp h with rfl|h;exact UN;rcases List.mem_cons.mp h with rfl|h;exact UO;rcases List.mem_cons.mp h with rfl|h;exact UP;cases h
def ACI:L (Nat×L N3):=[(0,[]),(2,[]),(1,[]),(4,[]),(3,[]),(1,[(0,1,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(2,[(3,1,2)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(2,[(1,0,1)])]
def NY:Tabs:=(ACI.map (mkCut true Pt),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem ZL:TabsP true K8 KW NY:=mkTabsP (cutsGood Ri (by decide+kernel)) (by decide+kernel)
def ZJ:LN:=[8,16,32,128,512,2048,4096]
def ZK:LN:=[1,2,4,64,256,1024,8192,16384,32768]
def UB:=toC16 NY.cuts
def UC:=toC16 (NY.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Mc:DagCfg true K8 KW SR NY 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) ZJ ZK UB UC:=mkDagCfg K3 ZL (by decide+kernel)
def NX:L LN:=[[0,1,3,2,5,4,6,12,13,14,17,8,15,16,18,19],[20,21,7,10,11,22,28,34,42,9,23,24,25,26,27,29],[30,31,32,33,35,36,37,38,39,40,41,43,44,45,46]]
def Nc:=[[BX,E,BM,C],BY::H0,Ef::H0,[Ar,0xaa88aa88aa88aa88,BM,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem UE:LevelN true KW 3 Nc:=levelStep_fast (nl:=0) (nx:=[]) (decHints NX 1 [4]) Mc (LevelN_nil true KW 2) rfl rfl (by decide+kernel)
def UQ:=toC16 Nc
theorem UI:4=Nc.length:=rfl
def Nd:=[AD::M::Fn,AD::Je,AA::M::HN,BC::E1,Am::M::HN,Ci::E1,[Ad,M,E,C,D],M::AE::HN,M::GZ,[M,E,A,J,D],[BF,Ar,E,C],[A9,AE,E,C,D],BX::GZ,BX::E1,0x88aa88aa88aa88aa::E1,BY::E1,[AE,E,A,Aa,D],[AE,E,Bh,C,D],Ed::E1,Ef::E1,[Ar,E,A,BM,C],[Ar,E,A,C,EI],Ar::Je,[Ar,E,BM,C],E::An::Gh,[E,A,BK,C,D],[E,A,Bm,C,D],[E,A,Bf,C,D],[E,A,Bh,C,D],[E,A,BM,C,D],[E,A,J,Aa,D],[E,A,C,Ai,D],[E,Bm,C,D],[E,Bh,C,D],[E,BM,C,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem UF:LevelN true KW 4 Nd:=levelStep_fast (nl:=4) (nx:=UQ) (decHints NX 62 [0xe4240b1480e06320,0x962033820076eb21,0x72427b20942010e4,0x9b66520b2041441b,0x9b2427b24]) Mc UE UI rfl (by decide+kernel)
def UR:=toC16 Nd
theorem UJ:35=Nd.length:=rfl
def Ne:=[AD::Fn,AA::E1,Am::E1,Ad::E1,M::E1,S::E1,AE::E1,GZ,Ju,I0,[E,A,C,Aa,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem UG:LevelN true KW 5 Ne:=levelStep_fast (nl:=35) (nx:=UR) (decHints NX 228 [0x578b88b5e05e1010,0x2e0521120035bc30,0x3221dcc235c00295,0x30e122b51212113,0x32e032112dc55a0e,0x321120e353c00a3b,0xb30b335375b94b3b,0x3ac252112c0022b6,0xec4c305120e13121,0x50021120033fba2d,0x29c7c20104bbb0e0,0xb45e0400c28c2ab4,0x33223dfc23015b4c,0x120111e04001c252,0xd31201b02211221,0x621e1211216bdb23,0x50e38cb0506c5bb3,0x21125db3353]) Mc UF UJ rfl (by decide+kernel)
def US:=toC16 Ne
theorem UK:11=Ne.length:=rfl
def UD:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem UH:LevelN true KW 6 UD:=levelStep_fast (nl:=11) (nx:=US) (decHints NX 26 [0x104b5b0803b01b03,0x116ba1132b3ab307,9]) Mc UG UK rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem NW:LowN true K8 KW 7:=lowSearch K3 UH (by decide+kernel)
def Ls:Nat:=2233256542012841726
def Md:LN:=[0,1,2,3]
def SS:L N3:=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem NZ:baseOK Ls Md SS=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem UY:SliceProp true Md Ls (6148914691236517205,4,[1,2,3],false):=mkSlice (w:=0) NZ KL KP (by decide+kernel)
def Pu:L SliceD:=[(6148914691236517205,4,[1,2,3],false)]
theorem Rj:∀ s ∈ Pu,SliceProp true Md Ls s:=fun s h=>by unfold Pu at h;rcases List.mem_cons.mp h with rfl|h;exact UY;cases h
def ACJ:L (Nat×L N3):=[(0,[])]
def N0:Tabs:=(ACJ.map (mkCut true Pu),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem ZO:TabsP true Md Ls N0:=mkTabsP (cutsGood Rj (by decide+kernel)) (by decide+kernel)
def ZM:LN:=[2,4,8,16,32,64,128,512,1024,2048,4096]
def ZN:LN:=[1,256,8192,16384,32768]
def UT:=toC16 N0.cuts
def UU:=toC16 (N0.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem UV:DagCfg true Md Ls SS N0 1 1 31 11 5 32 1162219258676257 36028797018963967 ZM ZN UT UU:=mkDagCfg NZ ZO (by decide+kernel)
def ACL:L LN:=[[0]]
def UW:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem UX:LevelN true Ls 4 UW:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACL 2 [0x4e0]) UV (LevelN_nil true Ls 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACK:LowN true Md Ls 5:=lowSearch NZ UX (by decide+kernel)
def Lt:Nat:=2228752873664945902
def Me:LN:=[0,1,2,3]
def ST:L N3:=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem ML:baseOK Lt Me ST=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem U4:SliceProp true Me Lt (6148914691236517205,4,[1,2,3],false):=mkSlice (w:=0) ML K2 K4 (by decide+kernel)
def Pv:L SliceD:=[(6148914691236517205,4,[1,2,3],false)]
theorem Rk:∀ s ∈ Pv,SliceProp true Me Lt s:=fun s h=>by unfold Pv at h;rcases List.mem_cons.mp h with rfl|h;exact U4;cases h
def ACM:L (Nat×L N3):=[(0,[])]
def N1:Tabs:=(ACM.map (mkCut true Pv),[],[[]],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxHeartbeats 0 in
theorem ZR:TabsP true Me Lt N1:=mkTabsP (cutsGood Rk (by decide+kernel)) (by decide+kernel)
def ZP:LN:=[2,4,8,32,64,128,512,1024,2048,4096]
def ZQ:LN:=[1,16,256,8192,16384,32768]
def UZ:=toC16 N1.cuts
def U0:=toC16 (N1.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem U1:DagCfg true Me Lt ST N1 1 1 63 10 6 64 18300341342965825 1152921504606846975 ZP ZQ UZ U0:=mkDagCfg ML ZR (by decide+kernel)
def ACN:L LN:=[[0]]
def U2:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem U3:LevelN true Lt 4 U2:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACN 2 [0x7e0]) U1 (LevelN_nil true Lt 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SU:LowN true Me Lt 5:=lowSearch ML U3 (by decide+kernel)
def Lu:Nat:=4534631067787607790
def Mf:LN:=[0,1,2,3]
def SV:L N3:=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem N2:baseOK Lu Mf SV=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Va:SliceProp true Mf Lu (6148914691236517205,4,[1,2,3],false):=mkSlice (w:=0) N2 K2 K4 (by decide+kernel)
def Pw:L SliceD:=[(6148914691236517205,4,[1,2,3],false)]
theorem Rl:∀ s ∈ Pw,SliceProp true Mf Lu s:=fun s h=>by unfold Pw at h;rcases List.mem_cons.mp h with rfl|h;exact Va;cases h
def ACO:L (Nat×L N3):=[(0,[])]
def N5:Tabs:=(ACO.map (mkCut true Pw),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem ZU:TabsP true Mf Lu N5:=mkTabsP (cutsGood Rl (by decide+kernel)) (by decide+kernel)
def ZS:LN:=[2,4,8,32,64,128,512,1024,2048,4096,8192]
def ZT:LN:=[1,16,256,16384,32768]
def U5:=toC16 N5.cuts
def U6:=toC16 (N5.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem U7:DagCfg true Mf Lu SV N5 1 1 31 11 5 32 1162219258676257 36028797018963967 ZS ZT U5 U6:=mkDagCfg N2 ZU (by decide+kernel)
def ACQ:L LN:=[[0]]
def U8:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem U9:LevelN true Lu 4 U8:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACQ 2 [0x4e0]) U7 (LevelN_nil true Lu 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACP:LowN true Mf Lu 5:=lowSearch N2 U9 (by decide+kernel)
def Lv:Nat:=9851774511022115000
def Mg:LN:=[0,1,2,3]
def SW:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem MM:baseOK Lv Mg SW=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Vg:SliceProp true Mg Lv (17361641481138401520,3,[3,1,0],true):=mkSlice (w:=4) MM Nb Pr (by decide+kernel)
def Px:L SliceD:=[(17361641481138401520,3,[3,1,0],true)]
theorem Rm:∀ s ∈ Px,SliceProp true Mg Lv s:=fun s h=>by unfold Px at h;rcases List.mem_cons.mp h with rfl|h;exact Vg;cases h
def ACR:L (Nat×L N3):=[(0,[])]
def N6:Tabs:=(ACR.map (mkCut true Px),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem ZX:TabsP true Mg Lv N6:=mkTabsP (cutsGood Rm (by decide+kernel)) (by decide+kernel)
def ZV:LN:=[8,16,32,128,2048,32768]
def ZW:LN:=[1,2,4,64,256,512,1024,4096,8192,16384]
def Vb:=toC16 N6.cuts
def Vc:=toC16 (N6.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Vd:DagCfg true Mg Lv SW N6 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZV ZW Vb Vc:=mkDagCfg MM ZX (by decide+kernel)
def ACS:L LN:=[[0]]
def Ve:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Vf:LevelN true Lv 3 Ve:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACS 1 [0]) Vd (LevelN_nil true Lv 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SX:LowN true Mg Lv 4:=lowSearch MM Vf (by decide+kernel)
def KY:Nat:=7992322441884626666
def Lx:LN:=[0,1,2,3]
def SY:L N3:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem Lw:baseOK KY Lx SY=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Vr:SliceProp true Lx KY (14757395258967641292,5,[0,2,3],false):=mkSlice (w:=2) Lw L1 NI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vs:SliceProp true Lx KY (17361641481138401520,4,[0,1,3],false):=mkSlice (w:=4) Lw KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vt:SliceProp true Lx KY (18374966859414961920,4,[0,1,2],false):=mkSlice (w:=8) Lw KL KP (by decide+kernel)
def Pz:L SliceD:=[(14757395258967641292,5,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem Rn:∀ s ∈ Pz,SliceProp true Lx KY s:=fun s h=>by unfold Pz at h;rcases List.mem_cons.mp h with rfl|h;exact Vr;rcases List.mem_cons.mp h with rfl|h;exact Vs;rcases List.mem_cons.mp h with rfl|h;exact Vt;cases h
def ACT:L (Nat×L N3):=[(1,[]),(2,[]),(0,[]),(1,[(0,0,2)]),(2,[(0,0,2)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(3,0,1),(3,3,2)]),(0,[(3,0,2),(3,3,1)]),(1,[(2,0,2)]),(1,[(2,0,2),(3,3,1)])]
def N8:Tabs:=(ACT.map (mkCut true Pz),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem Z0:TabsP true Lx KY N8:=mkTabsP (cutsGood Rn (by decide+kernel)) (by decide+kernel)
def ZY:LN:=[2,8,32,64,128,512,1024,2048,8192,16384]
def ZZ:LN:=[1,4,16,256,4096,32768]
def Vh:=toC16 N8.cuts
def Vi:=toC16 (N8.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Mh:DagCfg true Lx KY SY N8 14 14 63 10 6 64 18300341342965825 1152921504606846975 ZY ZZ Vh Vi:=mkDagCfg Lw Z0 (by decide+kernel)
def N7:L LN:=[[0,1,2,3,4,16,5,6,7,8,15,9,22,10,11,14],[18,26,17,23,12,13,19,20,21,24,25,27,28,29,30,31]]
def Nf:=[[Au,E,0xcc40cc40cc40cc40,C],[Ba,E,El,D],[E,0xc444c444c444c444,C,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Vk:LevelN true KY 3 Nf:=levelStep_fast (nl:=0) (nx:=[]) (decHints N7 3 [0xab34]) Mh (LevelN_nil true KY 2) rfl rfl (by decide+kernel)
def Vu:=toC16 Nf
theorem Vo:3=Nf.length:=rfl
def Ng:=[BC::E1,0x5000500050005000::E1,Au::AE::HN,[Au,E,De,A,C],[Au,E,A,J,D],[Au,E,A,C,0xff50ff50ff50ff50],BX::E1,Ba::Cm::HN,Ba::GZ,[Ba,E,A,J,C],[Ba,E,A,EH,D],D8::E1,Db::E1,Cm::E1,Cm::HN,E::De::Hq,E::De::Gh,[E,A,C,B4,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Vl:LevelN true KY 4 Ng:=levelStep_fast (nl:=3) (nx:=Vu) (decHints N7 31 [0xb340e140349b0152,0xe3b34a340030034,0x30e2b4]) Mh Vk Vo rfl (by decide+kernel)
def Vv:=toC16 Ng
theorem Vp:18=Ng.length:=rfl
def Nh:=[Au::E1,Ba::E1,AE::E1,Ju,I0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Vm:LevelN true KY 5 Nh:=levelStep_fast (nl:=18) (nx:=Vv) (decHints N7 108 [0x7b0e1bba05822800,0x105b88080e052c3c,0xc0cdb0e0eba92291,0x18b10e90e11b11b1,0xe0fb116b05622600,0x6b72271140660650,0x110e71b1e11bcb00,0xb8b15b0a4b4c6b3,0x13e0110b00b20b2]) Mh Vl Vp rfl (by decide+kernel)
def Vw:=toC16 Nh
theorem Vq:5=Nh.length:=rfl
def Vj:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Vn:LevelN true KY 6 Vj:=levelStep_fast (nl:=5) (nx:=Vw) (decHints N7 24 [0x22a117b4b0051e2,0x105b22111e20]) Mh Vm Vq rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Py:LowN true Lx KY 7:=lowSearch Lw Vn (by decide+kernel)
def Ly:Nat:=863015447165537274
def Mi:LN:=[0,1,2,3]
def SZ:L N3:=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem N9:baseOK Ly Mi SZ=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem VC:SliceProp true Mi Ly (6148914691236517205,4,[2,1,3],false):=mkSlice (w:=0) N9 Lf LU (by decide+kernel)
def PA:L SliceD:=[(6148914691236517205,4,[2,1,3],false)]
theorem Ro:∀ s ∈ PA,SliceProp true Mi Ly s:=fun s h=>by unfold PA at h;rcases List.mem_cons.mp h with rfl|h;exact VC;cases h
def ACU:L (Nat×L N3):=[(0,[])]
def Oa:Tabs:=(ACU.map (mkCut true PA),[],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem Z3:TabsP true Mi Ly Oa:=mkTabsP (cutsGood Ro (by decide+kernel)) (by decide+kernel)
def Z1:LN:=[2,8,16,32,64,128,256,512,2048]
def Z2:LN:=[1,4,1024,4096,8192,16384,32768]
def Vx:=toC16 Oa.cuts
def Vy:=toC16 (Oa.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Vz:DagCfg true Mi Ly SZ Oa 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) Z1 Z2 Vx Vy:=mkDagCfg N9 Z3 (by decide+kernel)
def ACW:L LN:=[[0]]
def VA:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem VB:LevelN true Ly 4 VA:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACW 2 [0x5e0]) Vz (LevelN_nil true Ly 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACV:LowN true Mi Ly 5:=lowSearch N9 VB (by decide+kernel)
def KX:Nat:=7694517372380015304
def Lc:LN:=[0,1,2,3]
def S0:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem Lb:baseOK KX Lc S0=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem VN:SliceProp true Lc KX (12297829382473034410,4,[1,3,2],false):=mkSlice (w:=1) Lb KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VO:SliceProp true Lc KX (14757395258967641292,4,[0,2,3],false):=mkSlice (w:=2) Lb KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VP:SliceProp true Lc KX (17361641481138401520,4,[1,0,3],false):=mkSlice (w:=4) Lb K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VQ:SliceProp true Lc KX (18374966859414961920,4,[0,1,2],false):=mkSlice (w:=8) Lb K2 K4 (by decide+kernel)
def PC:L SliceD:=[(12297829382473034410,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem Rp:∀ s ∈ PC,SliceProp true Lc KX s:=fun s h=>by unfold PC at h;rcases List.mem_cons.mp h with rfl|h;exact VN;rcases List.mem_cons.mp h with rfl|h;exact VO;rcases List.mem_cons.mp h with rfl|h;exact VP;rcases List.mem_cons.mp h with rfl|h;exact VQ;cases h
def ACX:L (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,2)]),(2,[(0,1,2)]),(3,[(0,1,2)]),(1,[(0,0,2)]),(0,[(2,0,2)]),(2,[(2,1,2)]),(3,[(2,1,2)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(1,[(2,0,2)])]
def Oc:Tabs:=(ACX.map (mkCut true PC),[],[[]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxHeartbeats 0 in
theorem Z6:TabsP true Lc KX Oc:=mkTabsP (cutsGood Rp (by decide+kernel)) (by decide+kernel)
def Z4:LN:=[8,64,128,512,2048,8192,16384]
def Z5:LN:=[1,2,4,16,32,256,1024,4096,32768]
def VD:=toC16 Oc.cuts
def VE:=toC16 (Oc.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Mj:DagCfg true Lc KX S0 Oc 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) Z4 Z5 VD VE:=mkDagCfg Lb Z6 (by decide+kernel)
def Ob:L LN:=[[0,1,2,3,5,6,4,7,9,14,16,10,17,18,19,8],[15,20,21,22,23,24,25,26,27,36,38,44,52,28,29,39],[40,41,42,45,46,47,48,49,50,53,11,12,13,30,31,32],[33,34,35,37,43,51]]
def Ni:=[BC::H0,0xcae0cae0cae0cae::Jo,[Al,E,H,D],DS::H0,[P,Ag,H,D],[P,Ar,H,A],P::H0,[BF,Ag,Ar,C],[BF,Ar,E,H],[BF,E,H,D],[A9,E,H,D],[Ag,Ar,H],[Ag,Ar,H,C],[Ag,Ar,H,D],E::0xb300b300b300b300::Hq,[E,A,0xd050d050d050d050,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem VG:LevelN true KX 3 Ni:=levelStep_fast (nl:=0) (nx:=[]) (decHints Ob 10 [0x5140461e544]) Mj (LevelN_nil true KX 2) rfl rfl (by decide+kernel)
def VR:=toC16 Ni
theorem VK:16=Ni.length:=rfl
def Nj:=[AD::N::Jo,AD::Jp,[AD,E,H,A,C],BC::E1,N::Ar::Jo,N::Ar::HN,Al::E1,DS::E1,P::G4,P::E1,AP::E1,Ae::G4,Ae::E1,BF::GZ,BF::E1,A9::E1,BX::GZ,BX::E1,D8::E1,Be::E1,0x7700770077007700::E1,Bl::G4,Bl::E1,Eb::GZ,Eb::E1,Ag::H0,Ag::Ar::Gh,[Ag,E,H,C,D],[Ag,E,H,D],Db::GZ,Db::E1,AE::G4,Ar::Jp,[Ar,E,H,A,C],Ar::G4,[Ar,E,Y,A,C],[Ar,E,A,J,C],[E,As,H,A,D],E::As::Gh,[E,H,A,J,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem VH:LevelN true KX 4 Nj:=levelStep_fast (nl:=16) (nx:=VR) (decHints Ob 140 [0xe5656840b885b80b,0xb62e490384b8661,0x21b03c2a210b774b,0xb03125216b13b2b1,0x3430ab2c319b08b7,0x7b744003371b6ab0,0x1cb20db3177bbcb7,0x966bbdb62b655221,0xb763b68b7650ab04,0x9b1446cb6b04466b,0x15a49001b100e5db,0x5a1]) Mj VG VK rfl (by decide+kernel)
def VS:=toC16 Nj
theorem VL:40=Nj.length:=rfl
def Nk:=[AD::Fn,N::HN,Ag::E1,AE::E1,GZ,Ju,E::H::Gh,G4,Jt,I0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem VI:LevelN true KX 5 Nk:=levelStep_fast (nl:=40) (nx:=VS) (decHints Ob 219 [0xd9885ba5e07e3030,0xb3b1e13e21211e21,0xeb0e02e14b90b4b2,0xc001006d33fb5d22,0xeb02117c6c1004c5,0x2004d330c003c11,0x9ddb778d03028c0e,0x9cac045e04c02d44,0x20c2c11fb0372b44,0x330e04005c003d2,0xeb433dc733cc3bbc,0x2aac6228c16c09b0,0x11220e1cb331c0e1,0x17c168b67d252ec5,0xad12165b569cbc1e,0xc07b0fb151e1bb55,0xc133e1ab221c133c,0x6b11c3dcfc201b00,0x232e230d32ec1]) Mj VH VL rfl (by decide+kernel)
def VT:=toC16 Nk
theorem VM:10=Nk.length:=rfl
def VF:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem VJ:LevelN true KX 6 VF:=levelStep_fast (nl:=10) (nx:=VT) (decHints Ob 28 [0x9302b3b0201b010a,0xb1318b15b217b6b0,0x2329]) Mj VI VM rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem PB:LowN true Lc KX 7:=lowSearch Lb VJ (by decide+kernel)
def LM:Nat:=17220338886723170042
def MO:LN:=[0,1,2,3]
def S1:L N3:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem LL:baseOK LM MO S1=true:=by decide+kernel
def S2:L SliceD:=[]
theorem Rq:∀ s ∈ S2, SliceProp true MO LM s:=fun _ h => by cases h
def ACY:L (Nat×L N3):=[]
def Od:Tabs:=(ACY.map (mkCut true S2),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem Z9:TabsP true MO LM Od:=mkTabsP (cutsGood Rq (by decide+kernel)) (by decide+kernel)
def Z7:LN:=[2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def Z8:LN:=[1,4,256,4096]
def VU:=toC16 Od.cuts
def VV:=toC16 (Od.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem VW:DagCfg true MO LM S1 Od 0 0 15 12 4 16 18764998447377 281474976710655 Z7 Z8 VU VV:=mkDagCfg LL Z9 (by decide+kernel)
def ACZ:L LN:=[]
def VX:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem VY:LevelN true LM 3 VX:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACZ 0 []) VW (LevelN_nil true LM 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem MN:LowN true MO LM 4:=lowSearch LL VY (by decide+kernel)
def Lz:Nat:=9842767174326323352
def Mk:LN:=[0,1,2,3]
def S3:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem MP:baseOK Lz Mk S3=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem V4:SliceProp true Mk Lz (17361641481138401520,4,[3,1,0],true):=mkSlice (w:=4) MP KR KT (by decide+kernel)
def PD:L SliceD:=[(17361641481138401520,4,[3,1,0],true)]
theorem Rr:∀ s ∈ PD,SliceProp true Mk Lz s:=fun s h=>by unfold PD at h;rcases List.mem_cons.mp h with rfl|h;exact V4;cases h
def AC0:L (Nat×L N3):=[(0,[])]
def Oe:Tabs:=(AC0.map (mkCut true PD),[],[[]],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem AAc:TabsP true Mk Lz Oe:=mkTabsP (cutsGood Rr (by decide+kernel)) (by decide+kernel)
def AAa:LN:=[8,16,128,2048,32768]
def AAb:LN:=[1,2,4,32,64,256,512,1024,4096,8192,16384]
def VZ:=toC16 Oe.cuts
def V0:=toC16 (Oe.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem V1:DagCfg true Mk Lz S3 Oe 1 1 2047 5 11 2048 17600780175361 36028797018963967 AAa AAb VZ V0:=mkDagCfg MP AAc (by decide+kernel)
def AC1:L LN:=[[0]]
def V2:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem V3:LevelN true Lz 4 V2:=levelStep_fast (nl:=0) (nx:=[]) (decHints AC1 2 [0xae0]) V1 (LevelN_nil true Lz 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem S4:LowN true Mk Lz 5:=lowSearch MP V3 (by decide+kernel)
def K0:Nat:=4389950722111454444
def LA:LN:=[0,1,2,3]
def S5:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem K9:baseOK K0 LA S5=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem We:SliceProp true LA K0 (6148914691236517205,4,[1,2,3],false):=mkSlice (w:=0) K9 K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Wf:SliceProp true LA K0 (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) K9 KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Wg:SliceProp true LA K0 (17361641481138401520,4,[0,1,3],false):=mkSlice (w:=4) K9 KR KT (by decide+kernel)
def PG:L SliceD:=[(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem Rt:∀ s ∈ PG,SliceProp true LA K0 s:=fun s h=>by unfold PG at h;rcases List.mem_cons.mp h with rfl|h;exact We;rcases List.mem_cons.mp h with rfl|h;exact Wf;rcases List.mem_cons.mp h with rfl|h;exact Wg;cases h
def AC5:L (Nat×L N3):=[(0,[]),(2,[]),(1,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(2,0,2),(3,3,1)])]
def Of:Tabs:=(AC5.map (mkCut true PG),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem AAr:TabsP true LA K0 Of:=mkTabsP (cutsGood Rt (by decide+kernel)) (by decide+kernel)
def AAp:LN:=[4,8,32,64,128,1024,2048,4096,8192]
def AAq:LN:=[1,2,16,256,512,16384,32768]
def V6:=toC16 Of.cuts
def V7:=toC16 (Of.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Nl:DagCfg true LA K0 S5 Of 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) AAp AAq V6 V7:=mkDagCfg K9 AAr (by decide+kernel)
def PF:L LN:=[[0,1,2,6,3,4,5,7,8,9]]
def Nm:=[[E,A,EA,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem V9:LevelN true K0 3 Nm:=levelStep_fast (nl:=0) (nx:=[]) (decHints PF 1 [6]) Nl (LevelN_nil true K0 2) rfl rfl (by decide+kernel)
def Wh:=toC16 Nm
theorem Wc:1=Nm.length:=rfl
def Nn:=[CC::E1,S::E1,Jt,[E,A,C,D,ER]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Wa:LevelN true K0 4 Nn:=levelStep_fast (nl:=1) (nx:=Wh) (decHints PF 12 [0x24020253102]) Nl V9 Wc rfl (by decide+kernel)
def Wi:=toC16 Nn
theorem Wd:4=Nn.length:=rfl
def V8:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Wb:LevelN true K0 5 V8:=levelStep_fast (nl:=4) (nx:=Wi) (decHints PF 19 [0x1e10e020015e0200,0x3e17398]) Nl Wa Wd rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem MQ:LowN true LA K0 6:=lowSearch K9 Wb (by decide+kernel)
def K1:Nat:=278101520482567132
def LB:LN:=[0,1,2,3]
def S6:L N3:=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem LP:baseOK K1 LB S6=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Wr:SliceProp true LB K1 (6148914691236517205,4,[1,2,3],false):=mkSlice (w:=0) LP La LI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Ws:SliceProp true LB K1 (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) LP Lf LU (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Wt:SliceProp true LB K1 (3689348814741910323,4,[3,0,2],false):=mkSlice (w:=0) LP Lf LU (by decide+kernel)
def PI:L SliceD:=[(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[3,0,2],false)]
theorem Ru:∀ s ∈ PI,SliceProp true LB K1 s:=fun s h=>by unfold PI at h;rcases List.mem_cons.mp h with rfl|h;exact Wr;rcases List.mem_cons.mp h with rfl|h;exact Ws;rcases List.mem_cons.mp h with rfl|h;exact Wt;cases h
def AC6:L (Nat×L N3):=[(0,[]),(2,[]),(1,[]),(1,[(0,1,2)]),(1,[(3,1,2)]),(1,[(0,1,2),(1,0,3)])]
def Og:Tabs:=(AC6.map (mkCut true PI),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem AAu:TabsP true LB K1 Og:=mkTabsP (cutsGood Ru (by decide+kernel)) (by decide+kernel)
def AAs:LN:=[4,8,16,64,128,256,512]
def AAt:LN:=[1,2,32,1024,2048,4096,8192,16384,32768]
def Wj:=toC16 Og.cuts
def Wk:=toC16 (Og.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem No:DagCfg true LB K1 S6 Og 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) AAs AAt Wj Wk:=mkDagCfg LP AAu (by decide+kernel)
def PH:L LN:=[[0,1,2,6,3,4,5,7,8,9]]
def Np:=[[E,C,Ai,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Wm:LevelN true K1 3 Np:=levelStep_fast (nl:=0) (nx:=[]) (decHints PH 1 [6]) No (LevelN_nil true K1 2) rfl rfl (by decide+kernel)
def Wu:=toC16 Np
theorem Wp:1=Np.length:=rfl
def Nq:=[A6::E1,Am::E1,I0,[E,A,C,D,Br]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Wn:LevelN true K1 4 Nq:=levelStep_fast (nl:=1) (nx:=Wu) (decHints PH 12 [0x201340250220]) No Wm Wp rfl (by decide+kernel)
def Wv:=toC16 Nq
theorem Wq:4=Nq.length:=rfl
def Wl:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Wo:LevelN true K1 5 Wl:=levelStep_fast (nl:=4) (nx:=Wv) (decHints PH 17 [0x7e10e020025e0100,0x7398]) No Wn Wq rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem S7:LowN true LB K1 6:=lowSearch LP Wo (by decide+kernel)
def LC:Nat:=287671815721845758
def Ml:LN:=[0,1,2,3]
def S8:L N3:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem LQ:baseOK LC Ml S8=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem WB:SliceProp true Ml LC (6148914691236517205,4,[1,2,3],false):=mkSlice (w:=0) LQ La LI (by decide+kernel)
def PJ:L SliceD:=[(6148914691236517205,4,[1,2,3],false)]
theorem Rv:∀ s ∈ PJ,SliceProp true Ml LC s:=fun s h=>by unfold PJ at h;rcases List.mem_cons.mp h with rfl|h;exact WB;cases h
def AC7:L (Nat×L N3):=[(0,[])]
def Oi:Tabs:=(AC7.map (mkCut true PJ),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem AAx:TabsP true Ml LC Oi:=mkTabsP (cutsGood Rv (by decide+kernel)) (by decide+kernel)
def AAv:LN:=[2,4,8,16,32,64,128,256,512]
def AAw:LN:=[1,1024,2048,4096,8192,16384,32768]
def Ww:=toC16 Oi.cuts
def Wx:=toC16 (Oi.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Wy:DagCfg true Ml LC S8 Oi 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) AAv AAw Ww Wx:=mkDagCfg LQ AAx (by decide+kernel)
def AC8:L LN:=[[0]]
def Wz:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem WA:LevelN true LC 4 Wz:=levelStep_fast (nl:=0) (nx:=[]) (decHints AC8 2 [0x8e0]) Wy (LevelN_nil true LC 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Oh:LowN true Ml LC 5:=lowSearch LQ WA (by decide+kernel)
def LD:Nat:=552262331160725418
def Mm:LN:=[0,1,2,3]
def S9:L N3:=[(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem Oj:baseOK LD Mm S9=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem WH:SliceProp true Mm LD (14757395258967641292,4,[0,2,3],false):=mkSlice (w:=2) Oj Lf LU (by decide+kernel)
def PK:L SliceD:=[(14757395258967641292,4,[0,2,3],false)]
theorem Rw:∀ s ∈ PK,SliceProp true Mm LD s:=fun s h=>by unfold PK at h;rcases List.mem_cons.mp h with rfl|h;exact WH;cases h
def AC9:L (Nat×L N3):=[(0,[])]
def Ok:Tabs:=(AC9.map (mkCut true PK),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem AAA:TabsP true Mm LD Ok:=mkTabsP (cutsGood Rw (by decide+kernel)) (by decide+kernel)
def AAy:LN:=[2,8,32,128,256,512,1024]
def AAz:LN:=[1,4,16,64,2048,4096,8192,16384,32768]
def WC:=toC16 Ok.cuts
def WD:=toC16 (Ok.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem WE:DagCfg true Mm LD S9 Ok 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) AAy AAz WC WD:=mkDagCfg Oj AAA (by decide+kernel)
def ADb:L LN:=[[0]]
def WF:=[E1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem WG:LevelN true LD 4 WF:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADb 2 [0x5e0]) WE (LevelN_nil true LD 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADa:LowN true Mm LD 5:=lowSearch Oj WG (by decide+kernel)
def KF:Nat:=278377497901203164
def KJ:LN:=[0,1,2,3,4]
def Ta:L N3:=[(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem KM:baseOK KF KJ Ta=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem WS:SliceProp true KJ KF (3689348814741910323,7,[3,0,2,4],false):=mkSlice (w:=0) KM K3 NW (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WT:SliceProp true KJ KF (1085102592571150095,6,[0,1,3,4],false):=mkSlice (w:=0) KM K9 MQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WU:SliceProp true KJ KF (18446462603027742720,6,[0,1,2,3],false):=mkSlice (w:=16) KM LP S7 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WV:SliceProp true KJ KF (6148914691236517205,5,[1,2,3,4],false):=mkSlice (w:=0) KM ML SU (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WW:SliceProp true KJ KF (12297829382473034410,5,[1,2,3,4],false):=mkSlice (w:=1) KM ME SA (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WX:SliceProp true KJ KF (18374966859414961920,5,[0,1,2,4],false):=mkSlice (w:=8) KM LQ Oh (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WY:SliceProp true KJ KF (17361641481138401520,4,[4,3,0,1],true):=mkSlice (w:=4) KM MM SX (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WZ:SliceProp true KJ KF (281470681808895,4,[1,3,2,0],false):=mkSlice (w:=0) KM LL MN (by decide+kernel)
set_option maxHeartbeats 0 in
theorem W0:SliceProp true KJ KF (1229782938247303441,4,[2,3,4],false):=mkSlice (w:=0) KM K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem W1:SliceProp true KJ KF (361700864190383365,4,[1,3,4],false):=mkSlice (w:=0) KM K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Ry:SliceProp true KJ KF (723401728380766730,4,[1,3,4],false):=mkSlice (w:=1) KM KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Rz:SliceProp true KJ KF (6124988953138320640,4,[1,2,4],false):=mkSlice (w:=8) KM La LI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RA:SliceProp true KJ KF (3674993371882992384,4,[0,2,4],false):=mkSlice (w:=8) KM KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RB:SliceProp true KJ KF (1080880403494997760,4,[0,1,4],false):=mkSlice (w:=8) KM KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RC:SliceProp true KJ KF (6148820867675914240,4,[1,2,3],false):=mkSlice (w:=16) KM La LI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RD:SliceProp true KJ KF (12297641735351828480,4,[1,2,3],false):=mkSlice (w:=17) KM Lf LU (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RE:SliceProp true KJ KF (11574427654092267680,3,[1,3,4],false):=mkSlice (w:=5) KM Nb Pr (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RF:SliceProp true KJ KF (3472328296227680304,3,[4,0,3],true):=mkSlice (w:=4) KM K5 Lg (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RG:SliceProp true KJ KF (56294136361779,3,[3,2,0],false):=mkSlice (w:=0) KM K5 Lg (by decide+kernel)
def PL:L SliceD:=[(3689348814741910323,7,[3,0,2,4],false),(1085102592571150095,6,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(6148914691236517205,5,[1,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(17361641481138401520,4,[4,3,0,1],true),(281470681808895,4,[1,3,2,0],false),(1229782938247303441,4,[2,3,4],false),(361700864190383365,4,[1,3,4],false),(723401728380766730,4,[1,3,4],false),(6124988953138320640,4,[1,2,4],false),(3674993371882992384,4,[0,2,4],false),(1080880403494997760,4,[0,1,4],false),(6148820867675914240,4,[1,2,3],false),(12297641735351828480,4,[1,2,3],false),(11574427654092267680,3,[1,3,4],false),(3472328296227680304,3,[4,0,3],true),(56294136361779,3,[3,2,0],false)]
set_option maxHeartbeats 0 in
theorem Rx:∀ s ∈ PL,SliceProp true KJ KF s:=fun s h=>by unfold PL at h;rcases List.mem_cons.mp h with rfl|h;exact WS;rcases List.mem_cons.mp h with rfl|h;exact WT;rcases List.mem_cons.mp h with rfl|h;exact WU;rcases List.mem_cons.mp h with rfl|h;exact WV;rcases List.mem_cons.mp h with rfl|h;exact WW;rcases List.mem_cons.mp h with rfl|h;exact WX;rcases List.mem_cons.mp h with rfl|h;exact WY;rcases List.mem_cons.mp h with rfl|h;exact WZ;rcases List.mem_cons.mp h with rfl|h;exact W0;rcases List.mem_cons.mp h with rfl|h;exact W1;rcases List.mem_cons.mp h with rfl|h;exact Ry;rcases List.mem_cons.mp h with rfl|h;exact Rz;rcases List.mem_cons.mp h with rfl|h;exact RA;rcases List.mem_cons.mp h with rfl|h;exact RB;rcases List.mem_cons.mp h with rfl|h;exact RC;rcases List.mem_cons.mp h with rfl|h;exact RD;rcases List.mem_cons.mp h with rfl|h;exact RE;rcases List.mem_cons.mp h with rfl|h;exact RF;rcases List.mem_cons.mp h with rfl|h;exact RG;cases h
def ADc:L (Nat×L N3):=[(3,[]),(5,[]),(11,[]),(4,[]),(2,[]),(7,[]),(1,[]),(8,[]),(6,[]),(13,[]),(12,[]),(9,[]),(15,[]),(10,[]),(18,[]),(0,[]),(14,[]),(0,[(0,0,3)]),(8,[(0,1,2)]),(0,[(0,0,3),(1,1,4)]),(17,[]),(9,[(0,1,2)]),(10,[(0,1,2)]),(0,[(2,0,2)]),(0,[(3,2,3)]),(0,[(0,0,3),(1,2,4)]),(16,[]),(0,[(2,0,3)]),(0,[(0,0,3),(2,1,4)]),(0,[(3,2,3),(3,4,0)]),(0,[(0,0,3),(1,1,4),(0,0,5)]),(13,[(1,0,2)]),(15,[(0,1,2)]),(0,[(3,2,3),(1,4,1)]),(0,[(1,1,2)]),(0,[(3,1,3)]),(2,[(1,2,3)]),(0,[(0,0,3),(1,1,2)]),(0,[(2,0,1)])]
def Om:Tabs:=(ADc.map (mkCut true PL),[],[[]],[2,3,4,6,7,9,10,11,12,13,14,15,18,19,20,22,23,24,25],[0,1,5,8,16,17,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem AAD:TabsP true KJ KF Om:=mkTabsP (cutsGood Rx (by decide+kernel)) (by decide+kernel)
def AAB:LN:=[4,8,16,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,4194304,8388608,16777216,33554432]
def AAC:LN:=[1,2,32,256,65536,131072,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def WI:=toC16 Om.cuts
def WJ:=toC16 (Om.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Mn:DagCfg true KJ KF Ta Om 39 39 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) AAB AAC WI WJ:=mkDagCfg KM AAD (by decide+kernel)
def Ol:L LN:=[[2,1,0,5,9,4,7,3,12,6,14,10,8,11,17,13],[16,19,15,18,21,22,23,24,25,39,44,45,27,28,29,48],[52,30,40,41,42,43,47,51,20,31,32,33,46,49,50,26],[34,35,36,37,53,54,57,38,55,56,58,59,60,61,62,63],[64,65,66,67,68,69,70]]
def Nr:=[[AD,A,C,I,Bn],[BB,A,C,I,D,By],BB::ID,[C5,E,A,Av,I,D],Dc::GQ,[Ar,A,C,I,Bn],[E,A,BN,C,I],0xafaaaaaaafaaaaaa::FR,CH::GQ,CH::FR,[A,C,I,EM,D,Bn],[A,C,I,EM,Bn],H8,[A,C,I,D,Bn,By]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem WL:LevelN true KF 5 Nr:=levelStep_fast (nl:=0) (nx:=[]) (decHints Ol 94 [0x88b88b8b8081e08b,0x808b304fc1e09b,0xaa00448b88b8b8,0xa8331140ea334fc,0x8800a838831ea880,0xc6cab6c0080831ea,0xa8a0aa4e089b6c86,0x80e03]) Mn (LevelN_nil true KF 4) rfl rfl (by decide+kernel)
def W2:=toC16 Nr
theorem WP:14=Nr.length:=rfl
def Ns:=[[AD,E,A,C,I],BB::FR,BB::FA,BB::E0,C5::Hv,C5::Fd,[Am,E,A,Av,D,G],Bt::Dc::E0,Bt::E::GQ,Bt::Hv,Bt::CH::E0,0x5500000055000000::Hv,0x5550555055505550::E0,D6::Hv,Dc::E0,[Ar,E,A,C,I],0xaaa0aaa0aaa0aaa0::E0,E::GQ,[E,A,C,Av,I,D],E::H8,[E,A,C,I,D,By],Hb,[E,A,C,D,0xff550000ff550000],[E,A,C,D,0xffaa0000ffaa0000],[E,A,C,D,B5],E::GR,E::ID,E::Jq,CH::E0,H8,Jv,[A,C,D,Bn,G]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem WM:LevelN true KF 6 Ns:=levelStep_fast (nl:=14) (nx:=W2) (decHints Ol 954 [0xb0088e10b11011,0x40b440e0eb2e042e,0x8e02c001e41e0b0e,0x32c9ba2c2ca3e0cc,0xe039b7c32c2e03aa,0x3aa3e0731e0a05b2,0x332b8c33aa3a036a,0x62205b33e0335b5b,0x36631e03e601fe2,0x31d834e032b2b31e,0xc40e3430b3a3003,0x33a44a49b3349caa,0x63a32230e7324334,0x341b41baa33431b3,0x21121b4201b2431b,0xb1b009004b41b092,0x63a372b3001011b2,0xb1b2ba33ac0031b3,0xcbc5b331b332b1b2,0x334c8303534331a,0x1e30e133550b3a30,0xa45b3348aa0c4311,0x3a322b3553933a44,0x1ba833bc3ec31b3a,0xcc038331b334b1b8,0x5b030043ab30b3a3,0x72e03a0aa1e03008,0x1b0b1b41e01e12e0,0x41b43e11e0b1e144,0x35b30b3a3053e11b,0xb030e10e02121204,0x205a0aa0e0232085,0x36631e03e6ee262,0xe13e032b1b31e,0x45e08b2e056e08b,0x8b40b8b8b40e0fb0,0x229b49b48b0b8b0b,0x1e11e61e13e6ce26,0x2723c3c3e11b41b4,0x55143c3c63c64fc7,0xe41b1b3114134331,0xe084041e08340c30,0x8d09b0b80b48d42,0x19b0839b83009c40,0xe080808080080110,0x6b300eb0e0fb0032,0xb4846b0b80b6b06b,0xdbdb10101581e08a,0xb44db808049b7c5c,0x3443434db0bdb0bd,0xe38c4d15150e47d3,0x5bae262215517d91,0x1e136631e13e60e2,0x1014e07003e13443,0x10e40b440e07001e,0x134431e130b0b31e,0x41e01e14e00b003e,0xb0b31e1441b0b1b,0x200b3e1341b31e13,0xb3360b340b2e020,0x7e1341b3351b530b,0xc61b641b7272dcdc,0x151531b31b331b4d,0xe2622151b5111b44,0x1b41e11e61e13e6c,0x2bae70d1e73e11b4,0xdaeca4b2b1b0d1b,0xb1b31b2b1b2b3883,0xba6b6ba30e84c332,0x6b6b06b0a3aa36b6,0xb3ab5c36b6b86b8a,0xe00e8ab88abec00a,0x3aa3aaeb0803d2d0,0x8334b4d33883a8aa,0x8383088002008338,0xa0e4b6b4b4b00830,0x4b38836b2e76b00,0x70707738831e74b0,0xe00e708806b3]) Mn WL WP rfl (by decide+kernel)
def W3:=toC16 Ns
theorem WQ:32=Ns.length:=rfl
def Nt:=[O::E1,AD::Fd,IL,AA::Fd,IM,Jw,Ba::Fd,D6::Fd,Ar::Fd,Dd::Fd,[E,A,C,Av,D,G],Hv,HO,E::Hk,Gk]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem WN:LevelN true KF 7 Nt:=levelStep_fast (nl:=32) (nx:=W3) (decHints Ol 885 [0x1c01c803b7e50550,0xb1c1c4011040800b,0xe241140b110b1c40,0x1e270f41e260e263,0xf5b1e2551e212299,0xb2216e242e262220,0x1e11e61e13e60e25,0x10123e1eb5b111e4,0x40e160e10b0e120e,0xe00b003b52e190e1,0xe40b441e01e1014,0xe11e51e11e50b2e1,0xe272260e263e253,0x224b0e250e200e21,0xe96994e202296e26,0x4e01e91e01e61e00,0xb1b4461b2071b742,0xb54fb1b0e90e164b,0x900bbb0bb4b04451,0x94b04b001109900c,0xbbb0b41140e9bb9,0x41441e9190e199bb,0xd2b7380f72d82314,0xe56acb3cba639d21,0xb595edbc1314fb30,0xb0e98998cb2bcb82,0x4a0e9cb991e58442,0x4c3e5951e91e5cb4,0x70e070e0700e11e5,0x70e0700e20070e0,0x1227020020027020,0xb46cd4b602021221,0x4840110868601104,0x60e75b3e71001008,0x710107790e74b0e7,0x2727275b2771e25b,0x66d4b65227722020,0x2b1e56d0064b2b,0x263e205505c2e54b,0x202290e22b0e260e,0x245e26225b0e250e,0x1e601103e65e212,0x1ad5b002b42b4011,0xb0e260e263e20100,0x72200e210e290e22,0x1e03e61e25ae2622,0x27723e01e51e01e5,0x427022e72292272b,0xe7670e95d9972720,0x90e286865d0062b2,0x102b782e90c9009,0xbd87750e72b0e71,0xbd00b3b03b3b0088,0xad03d7c090ffd040,0xb3b40b3b3b40eb11,0xb0b13b10b3b0b3b0,0xe54114ac400f43,0x782040800b3b03b8,0xb0739c8c20b0fa0f,0x45c500550e05b115,0xb3ba633b40b3b3b,0xb53b0b13b10b3b36,0x9460f10f933b2e50,0xe54c2e5454114fb3,0x2002702112e52e10,0x2100e12212200270,0x62e14460b4600270,0x192e10b60b60b2e1,0x130f85e10e22e42e,0x2e14e00b0011551e,0x1e0cc10120e1dd12,0xb2e162e10e90b99,0xf8e11e9193e1912e,0x11551e140f50]) Mn WM WQ rfl (by decide+kernel)
def W4:=toC16 Nt
theorem WR:15=Nt.length:=rfl
def WK:=[Fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem WO:LevelN true KF 8 WK:=levelStep_fast (nl:=15) (nx:=W4) (decHints Ol 37 [0x7c5cbc99c2d93e7b,0x7b90e7b91d554c0c,0xb559ac99d97b553e,0x8ceb553dccf]) Mn WN WR rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADd:LowN true KJ KF 9:=lowSearch KM WO (by decide+kernel)
def LE:Nat:=9842820088323422392
def Mo:LN:=[0,1,2,3,4]
def Tb:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,5,21)]
set_option maxHeartbeats 0 in
theorem On:baseOK LE Mo Tb=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Xa:SliceProp true Mo LE (17361641481138401520,5,[4,3,1,0],true):=mkSlice (w:=4) On MJ SN (by decide+kernel)
def PM:L SliceD:=[(17361641481138401520,5,[4,3,1,0],true)]
theorem RH:∀ s ∈ PM,SliceProp true Mo LE s:=fun s h=>by unfold PM at h;rcases List.mem_cons.mp h with rfl|h;exact Xa;cases h
def ADe:L (Nat×L N3):=[(0,[])]
def Oo:Tabs:=(ADe.map (mkCut true PM),[],[[]],[3,4,5,7,11,12,13,15,19,20,23,27,31],[0,1,2,6,8,9,10,14,16,17,18,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem AAG:TabsP true Mo LE Oo:=mkTabsP (cutsGood RH (by decide+kernel)) (by decide+kernel)
def AAE:LN:=[8,16,32,128,2048,4096,8192,32768,524288,1048576,8388608,134217728,2147483648]
def AAF:LN:=[1,2,4,64,256,512,1024,16384,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def W5:=toC16 Oo.cuts
def W6:=toC16 (Oo.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem W7:DagCfg true Mo LE Tb Oo 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) AAE AAF W5 W6:=mkDagCfg On AAG (by decide+kernel)
def ADg:L LN:=[[0]]
def W8:=[Fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem W9:LevelN true LE 5 W8:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADg 2 [0xbe0]) W7 (LevelN_nil true LE 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADf:LowN true Mo LE 6:=lowSearch On W9 (by decide+kernel)
def LF:Nat:=16927623353465503680
def Mp:LN:=[0,1,2,3,4]
def Tc:L N3:=[(0,16,17),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem Op:baseOK LF Mp Tc=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Xg:SliceProp true Mp LF (14757395258967641292,4,[2,0,3,4],false):=mkSlice (w:=2) Op LL MN (by decide+kernel)
def PN:L SliceD:=[(14757395258967641292,4,[2,0,3,4],false)]
theorem RI:∀ s ∈ PN,SliceProp true Mp LF s:=fun s h=>by unfold PN at h;rcases List.mem_cons.mp h with rfl|h;exact Xg;cases h
def ADh:L (Nat×L N3):=[(0,[])]
def Oq:Tabs:=(ADh.map (mkCut true PN),[],[[]],[6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,5,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem AAJ:TabsP true Mp LF Oq:=mkTabsP (cutsGood RI (by decide+kernel)) (by decide+kernel)
def AAH:LN:=[64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def AAI:LN:=[1,2,4,8,16,32,65536,262144,1048576,16777216,67108864,268435456]
def Xb:=toC16 Oq.cuts
def Xc:=toC16 (Oq.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Xd:DagCfg true Mp LF Tc Oq 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) AAH AAI Xb Xc:=mkDagCfg Op AAJ (by decide+kernel)
def ADj:L LN:=[[0]]
def Xe:=[Fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xf:LevelN true LF 4 Xe:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADj 1 [0]) Xd (LevelN_nil true LF 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADi:LowN true Mp LF 5:=lowSearch Op Xf (by decide+kernel)
def KG:Nat:=287948746623221724
def KO:LN:=[0,1,2,3,4]
def Td:L N3:=[(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem KQ:baseOK KG KO Td=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Xv:SliceProp true KO KG (3689348814741910323,7,[0,3,4,2],false):=mkSlice (w:=0) KQ K6 Pi (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Xw:SliceProp true KO KG (12297829382473034410,6,[1,2,3,4],false):=mkSlice (w:=1) KQ MG SH (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Xx:SliceProp true KO KG (6148914691236517205,5,[1,2,3,4],false):=mkSlice (w:=0) KQ NZ ACK (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Xy:SliceProp true KO KG (17361641481138401520,5,[3,4,0,1],true):=mkSlice (w:=4) KQ MP S4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Xz:SliceProp true KO KG (18446462603027742720,5,[0,1,2,3],false):=mkSlice (w:=16) KQ LQ Oh (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XA:SliceProp true KO KG (723401728380766730,5,[1,3,4],false):=mkSlice (w:=1) KQ L1 NI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XB:SliceProp true KO KG (71777214294589695,4,[1,4,2,0],false):=mkSlice (w:=0) KQ LL MN (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XC:SliceProp true KO KG (1229782938247303441,4,[2,3,4],false):=mkSlice (w:=0) KQ KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XD:SliceProp true KO KG (2459565876494606882,4,[3,4,2],false):=mkSlice (w:=1) KQ KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XE:SliceProp true KO KG (361700864190383365,4,[1,3,4],false):=mkSlice (w:=0) KQ KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RK:SliceProp true KO KG (11574427654092267680,4,[1,3,4],false):=mkSlice (w:=5) KQ KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RL:SliceProp true KO KG (3472328296227680304,4,[3,4,0],true):=mkSlice (w:=4) KQ NC PR (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RM:SliceProp true KO KG (6148820867675914240,4,[1,2,3],false):=mkSlice (w:=16) KQ La LI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RN:SliceProp true KO KG (3689292520605548544,4,[0,2,3],false):=mkSlice (w:=16) KQ KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RO:SliceProp true KO KG (1085086035472220160,4,[0,1,3],false):=mkSlice (w:=16) KQ KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RP:SliceProp true KO KG (14355442858917939,3,[4,2,0],false):=mkSlice (w:=0) KQ K5 Lg (by decide+kernel)
def PO:L SliceD:=[(3689348814741910323,7,[0,3,4,2],false),(12297829382473034410,6,[1,2,3,4],false),(6148914691236517205,5,[1,2,3,4],false),(17361641481138401520,5,[3,4,0,1],true),(18446462603027742720,5,[0,1,2,3],false),(723401728380766730,5,[1,3,4],false),(71777214294589695,4,[1,4,2,0],false),(1229782938247303441,4,[2,3,4],false),(2459565876494606882,4,[3,4,2],false),(361700864190383365,4,[1,3,4],false),(11574427654092267680,4,[1,3,4],false),(3472328296227680304,4,[3,4,0],true),(6148820867675914240,4,[1,2,3],false),(3689292520605548544,4,[0,2,3],false),(1085086035472220160,4,[0,1,3],false),(14355442858917939,3,[4,2,0],false)]
set_option maxHeartbeats 0 in
theorem RJ:∀ s ∈ PO,SliceProp true KO KG s:=fun s h=>by unfold PO at h;rcases List.mem_cons.mp h with rfl|h;exact Xv;rcases List.mem_cons.mp h with rfl|h;exact Xw;rcases List.mem_cons.mp h with rfl|h;exact Xx;rcases List.mem_cons.mp h with rfl|h;exact Xy;rcases List.mem_cons.mp h with rfl|h;exact Xz;rcases List.mem_cons.mp h with rfl|h;exact XA;rcases List.mem_cons.mp h with rfl|h;exact XB;rcases List.mem_cons.mp h with rfl|h;exact XC;rcases List.mem_cons.mp h with rfl|h;exact XD;rcases List.mem_cons.mp h with rfl|h;exact XE;rcases List.mem_cons.mp h with rfl|h;exact RK;rcases List.mem_cons.mp h with rfl|h;exact RL;rcases List.mem_cons.mp h with rfl|h;exact RM;rcases List.mem_cons.mp h with rfl|h;exact RN;rcases List.mem_cons.mp h with rfl|h;exact RO;rcases List.mem_cons.mp h with rfl|h;exact RP;cases h
def ADk:L (Nat×L N3):=[(2,[]),(4,[]),(1,[]),(3,[]),(5,[]),(12,[]),(6,[]),(7,[]),(13,[]),(0,[]),(15,[]),(11,[]),(10,[]),(14,[]),(9,[]),(1,[(3,2,3)]),(0,[(3,1,2)]),(12,[(1,0,1)]),(0,[(0,1,2)]),(1,[(0,2,3)]),(0,[(2,0,1)]),(7,[(0,1,2)]),(0,[(2,0,1),(3,1,2)]),(8,[]),(0,[(1,0,1)]),(1,[(1,2,3)]),(10,[(1,0,1)]),(0,[(1,0,1),(3,1,2)]),(1,[(2,2,3)]),(11,[(3,0,2)]),(1,[(1,2,3),(0,2,3)]),(13,[(1,0,2)]),(8,[(2,0,2)]),(5,[(0,0,1)]),(10,[(2,0,1)]),(14,[(2,0,2)]),(1,[(2,2,3),(1,4,0)])]
def Or:Tabs:=(ADk.map (mkCut true PO),[],[[]],[2,3,4,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25],[0,1,5,16,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem AAM:TabsP true KO KG Or:=mkTabsP (cutsGood RJ (by decide+kernel)) (by decide+kernel)
def AAK:LN:=[4,8,16,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432]
def AAL:LN:=[1,2,32,65536,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Xh:=toC16 Or.cuts
def Xi:=toC16 (Or.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Ld:DagCfg true KO KG Td Or 37 37 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) AAK AAL Xh Xi:=mkDagCfg KQ AAM (by decide+kernel)
def Mq:L LN:=[[0,1,5,4,3,7,6,2,8,10,13,12,11,15,17,9],[16,18,19,20,21,14,38,39,22,27,37,41,52,24,25,40],[46,53,23,26,30,42,49,50,28,29,31,43,44,45,47,54],[48,51,32,55,59,64,65,76,77,33,34,35,36,56,57,58],[60,61,62,63,66,67,68,69,70,71,72,73,74,75]]
def Nu:=[[AD,Cr,ES,G],[AD,Bw,0xfcff0000fcff0000,D],[AD,Bw,D,0xff230000ff230000],[Bw,0xfcfe0000fcfe0000,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xk:LevelN true KG 3 Nu:=levelStep_fast (nl:=0) (nx:=[]) (decHints Mq 4 [0xfd8c3b3b]) Ld (LevelN_nil true KG 2) rfl rfl (by decide+kernel)
def XF:=toC16 Nu
theorem Xq:4=Nu.length:=rfl
def Nv:=[[AD,0xdc00dc00dc00dc,Bw,D,G],[AD,0x300030003000300,Bw,D,G],[AD,Cr,Bw,D,G],[AD,Bw,D,ES,G],[Bw,0xfcfefcfefcfefcfe,D,G]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xl:LevelN true KG 4 Nv:=levelStep_fast (nl:=4) (nx:=XF) (decHints Mq 27 [0x8cbb3bedcb3b7d53,0x3b7d8c55fb538cfb,0x3b3b4c3b8c333b]) Ld Xk Xq rfl (by decide+kernel)
def XG:=toC16 Nv
theorem Xr:5=Nv.length:=rfl
def Nw:=[0xaaaaa000aaaaa::GR,[AD,AQ,Am,A,C,G],[AD,AQ,A,C,Br,G],AD::IE,[AD,A,C,I,Br,G],AD::GR,[AD,Bw,D,G],BB::ID,AQ::DL::E1,[AQ,E,A,C,D,B5],DL::E1,[E,A,C,I,0xff00aaaaff00aaaa,D],[E,A,C,I,D,EQ],[E,A,C,I,D,DA],[E,A,C,I,DA],[A,C,I,Bx,Cw],[A,C,D,0xffaa00aaffaa00aa,G],[Dl,C,D,Bx,G]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xm:LevelN true KG 5 Nw:=levelStep_fast (nl:=5) (nx:=XG) (decHints Mq 71 [0x50e30e50c550dc37,0x5e3bbbfb4ccb3b2e,0x9b229c1228826280,0x221e9b29c29c9c22,0x21e929c2622921e9,0xf1e21e92dc62009,33]) Ld Xl Xr rfl (by decide+kernel)
def XH:=toC16 Nw
theorem Xs:18=Nw.length:=rfl
def Nx:=[DH::Hv,O::AQ::E1,O::Hk,0xf0000000f0000::IL,AD::AQ::E0,AD::Am::E0,AD::Bt::E0,[AD,A,0xf050f050f050f050,D,G],AD::FA,[AD,A,C,D,Br,G],AD::Jq,BB::FA,BB::E0,AQ::IM,[AQ,E,A,C,0xf0fff0f0f0fff0f0,D,G],AQ::Hv,AQ::HO,AQ::Gk,AQ::Hk,0xff00f000ff00f0::Fd,0x5500ff005500ff00::Fd,Ed::E0,Dd::Hv,0xaaaa00aaaaaa00aa::E0,0xaaaaa0a0aaaaa0a0::E0,E::IE,Hb,[E,A,C,I,D,Br,G],[E,A,C,I,D,Cw],[E,A,C,0xff005500ff005500,D,G],Jx,[E,A,C,D,EQ,G],[E,A,C,D,DA,G],E::GR,[E,A,0xf0f0fafaf0f0fafa,D,G],[E,A,0xf0f0fff0f0f0fff0,D,G],E::Jq,E::Dl::FC,Jv,[A,C,I,D,Bx,G],[A,C,D,Bx,G,Cw]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xn:LevelN true KG 6 Nx:=levelStep_fast (nl:=18) (nx:=XH) (decHints Mq 928 [0x72a281bc5d1e1821,0x2d0e11e827b7277b,0x262811882264e13d,0xb237c5224d92288,0x9226cdc26233220b,0x5ca32dc261e2921e,0x5222b1e2db7070a4,0xb262230b0b35dbdb,0x990e30e26bbcb1ed,0x2260e3656960e30b,0xc2020bb63363394c,0xf63250bec50e322e,0x32330b30b3360b00,0x322e030032e05003,0xe31e21e51e30d353,0x922626c61e291e25,0xc630b3926965969,0xe30babec61e26226,0xe3ec50b530b70700,0x2accb0c330b36360,0x20030032e05000b2,0x20bab331e27e50e0,0x96990e26761e295e,0x26226ab1d6926965,0x3e54e078e050061e,0x5e26abab61e26556,0x99222b234abb22ba,0xe160e91e69911011,0xccb1413340e122b0,0x2230b0b35ebeb515,0x2eb2b1eeb662b770,0x70b70022b2b26262,0xb283e11e4588507,0xe070601e1440e842,0x5711700344356561,0x78e0500225500600,0xe41e2655632e44e0,0x27277b729b111e25,0x727b7a227b226dcc,0x76e0500111e9b27b,0xaa61e165563e54e0,0x44e00b6e05005e16,0xb5e11e41e11e532e,0xb44c0b70700b41b1,0x4a44141991b51b51,0x3461d0b664431134,0xc622628aa430cab3,0x6116a8160e810e21,0x62e0760e05163d1,0x1004343656556550,0x842670207670283e,0xa055e13e4686586,0x5e511e072b2e02b0,0x3e1bc0e1bc004343,0xe073c2e03c0ab005,0xd2cc0043433e5020,0xb1b1b7121773c226,0xb0b70fb070b70ac0,0x41410e1b51b51b40,0xe0300445ca31310e,0xe41e12e52e44e036,0xb221e40e28225e11,0x1688682e41e10e20,0x45e03005e11e41e,0x22e52e40e032e030,0xe24d6e283e25e41e,0xa61e168863e81e10,0x1e9696996997e16a,0x26262b601e2630b3,0xe9696596997b7b62,0x26222b62e2630b31,0xfc3cfcfc7b7b621c,0x1c26220b323fc225,0x227073c23c22b22]) Ld Xm Xs rfl (by decide+kernel)
def XI:=toC16 Nx
theorem Xt:41=Nx.length:=rfl
def Ny:=[DH::Fd,O::Fd,AD::Fd,AD::E0,IL,IM,Jw,Ar::Fd,Dd::Fd,HO,Gk,Jy,Jz,Hk]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xo:LevelN true KG 7 Ny:=levelStep_fast (nl:=41) (nx:=XI) (decHints Mq 774 [0xe0f41e050e053e0,0x90f0e0b0f0e0331e,0xe072e072e0700100,0xe31e11e50e353316,0xe1771102e1fb2e11,0x51e111f81e150f01,0x11331e1f0f41e14b,0xe2cb6e28220e16b,0x82e168863e81e121,0xe053e01bb6e16aa6,0x331e001f41e050,0xe070e020e010e07,0x771e070e070e07,0x50e353370e070e07,0x8b501e25e31e21e,0xe71d303dab058b,0x58b58b358b8b3202,0x323ac35c38b2258b,0x72b72b020c222d0d,0xc46d3a581e5b5802,0x2b26b1c6c0e13a44,0x8d2b2a22b285b25b,0xa85b5b821122b0c2,0x81185b5b85b5b85b,0xe11c6ca11acca4da,0xf044747744041bb0,0x432e450e41b0e440,0x431b1e370f41410e,0x9632e42e3ac2e32e,0x61e433e41b91b969,0xb0e404747404cc6a,0xa0e4a0e40e150e41,0xd2e32e431b2e344,0x81b81b832e431133,0xa140e10e431e4811,0x50e050e08b0e0a11,0x10e070030e040e0,0x5335e076e070020e,0x1e25e31e265560e3,0x30e040e050e053e0,0x70030f0e0c0f0e0,0x1e012e070075e070,0x2e321121e50e3533,0x26b6b0e2119d2311,0x21f77b02a27b286b,0xd2cd7b276bc5d027,0x86b6b82fb119d262,0xb966b6586b9566ba,0xf366b816b186b686,0xa11a6aad6463a480,0xc0e1bd15b1c6c0e1,0xc1e31e431b1e31c6,0x2e41e37404740435,0x442e1b2e4541e1b3,0x4daaad432e435e43,0x4321e3441414d0f4,0x160f102e1321e31e,0xe11e832e4717100e,0x143e1411e482e152,0x220e120f2e1a0f3e,0xe102e10e2dd6e28,0xea82e152e17e8710,0xb3e1bd142e132e11,0xc2c7c0e32c331e15,0x2c7c2c7c2c2e72c7,0xdcd78b71e31e71e3,0x3e78dcbd]) Ld Xn Xt rfl (by decide+kernel)
def XJ:=toC16 Ny
theorem Xu:14=Ny.length:=rfl
def Xj:=[Fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xp:LevelN true KG 8 Xj:=levelStep_fast (nl:=14) (nx:=XJ) (decHints Mq 37 [0xc71d737370e4b74b,0xe4b37fb72d74ccbc,0x35d3ac33d36e4b30,0xcbbbc5c0d]) Ld Xo Xu rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADl:LowN true KO KG 9:=lowSearch KQ Xp (by decide+kernel)
def KD:Nat:=861307656499100352
def KH:LN:=[0,1,2,3,4]
def Te:L N3:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem KK:baseOK KD KH Te=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem XU:SliceProp true KH KD (12297829382473034410,7,[1,3,2,4],false):=mkSlice (w:=1) KK K6 Pi (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XV:SliceProp true KH KD (6148914691236517205,7,[2,1,4,3],false):=mkSlice (w:=0) KK K3 NW (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XW:SliceProp true KH KD (3689348814741910323,6,[0,4,3,2],false):=mkSlice (w:=0) KK K9 MQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XX:SliceProp true KH KD (14757395258967641292,5,[0,2,3,4],false):=mkSlice (w:=2) KK MK SQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XY:SliceProp true KH KD (18374966859414961920,5,[0,1,2,4],false):=mkSlice (w:=8) KK N9 ACV (by decide+kernel)
set_option maxHeartbeats 0 in
theorem XZ:SliceProp true KH KD (18446462603027742720,5,[3,2,1,0],true):=mkSlice (w:=16) KK MH SJ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem X0:SliceProp true KH KD (281470681808895,4,[2,3,0,1],false):=mkSlice (w:=0) KK NK SC (by decide+kernel)
set_option maxHeartbeats 0 in
theorem X1:SliceProp true KH KD (5787213827046133840,4,[1,3,4],false):=mkSlice (w:=4) KK KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem X2:SliceProp true KH KD (1229782938247303441,4,[4,3,2],false):=mkSlice (w:=0) KK K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem X3:SliceProp true KH KD (2459565876494606882,4,[3,4,2],false):=mkSlice (w:=1) KK KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RR:SliceProp true KH KD (9838263505978427528,4,[2,3,4],false):=mkSlice (w:=3) KK KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RS:SliceProp true KH KD (11574427654092267680,4,[1,3,4],false):=mkSlice (w:=5) KK KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RT:SliceProp true KH KD (6124988953138320640,4,[2,1,4],false):=mkSlice (w:=8) KK Lf LU (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RU:SliceProp true KH KD (3674993371882992384,4,[0,2,4],false):=mkSlice (w:=8) KK KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RV:SliceProp true KH KD (12297641735351828480,4,[2,3,1],true):=mkSlice (w:=17) KK NC PR (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RW:SliceProp true KH KD (14757170082422194176,4,[0,2,3],false):=mkSlice (w:=18) KK OZ Sb (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RX:SliceProp true KH KD (23925738098196565,3,[2,4,1],false):=mkSlice (w:=0) KK K5 Lg (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RY:SliceProp true KH KD (47851476196393130,3,[2,4,1],false):=mkSlice (w:=1) KK K5 Lg (by decide+kernel)
set_option maxHeartbeats 0 in
theorem RZ:SliceProp true KH KD (14699973487531969536,3,[0,2,4],false):=mkSlice (w:=10) KK Nb Pr (by decide+kernel)
set_option maxHeartbeats 0 in
theorem R0:SliceProp true KH KD (6148820867675914240,3,[3,1,2],true):=mkSlice (w:=16) KK K5 Lg (by decide+kernel)
def PP:L SliceD:=[(12297829382473034410,7,[1,3,2,4],false),(6148914691236517205,7,[2,1,4,3],false),(3689348814741910323,6,[0,4,3,2],false),(14757395258967641292,5,[0,2,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(18446462603027742720,5,[3,2,1,0],true),(281470681808895,4,[2,3,0,1],false),(5787213827046133840,4,[1,3,4],false),(1229782938247303441,4,[4,3,2],false),(2459565876494606882,4,[3,4,2],false),(9838263505978427528,4,[2,3,4],false),(11574427654092267680,4,[1,3,4],false),(6124988953138320640,4,[2,1,4],false),(3674993371882992384,4,[0,2,4],false),(12297641735351828480,4,[2,3,1],true),(14757170082422194176,4,[0,2,3],false),(23925738098196565,3,[2,4,1],false),(47851476196393130,3,[2,4,1],false),(14699973487531969536,3,[0,2,4],false),(6148820867675914240,3,[3,1,2],true)]
set_option maxHeartbeats 0 in
theorem RQ:∀ s ∈ PP,SliceProp true KH KD s:=fun s h=>by unfold PP at h;rcases List.mem_cons.mp h with rfl|h;exact XU;rcases List.mem_cons.mp h with rfl|h;exact XV;rcases List.mem_cons.mp h with rfl|h;exact XW;rcases List.mem_cons.mp h with rfl|h;exact XX;rcases List.mem_cons.mp h with rfl|h;exact XY;rcases List.mem_cons.mp h with rfl|h;exact XZ;rcases List.mem_cons.mp h with rfl|h;exact X0;rcases List.mem_cons.mp h with rfl|h;exact X1;rcases List.mem_cons.mp h with rfl|h;exact X2;rcases List.mem_cons.mp h with rfl|h;exact X3;rcases List.mem_cons.mp h with rfl|h;exact RR;rcases List.mem_cons.mp h with rfl|h;exact RS;rcases List.mem_cons.mp h with rfl|h;exact RT;rcases List.mem_cons.mp h with rfl|h;exact RU;rcases List.mem_cons.mp h with rfl|h;exact RV;rcases List.mem_cons.mp h with rfl|h;exact RW;rcases List.mem_cons.mp h with rfl|h;exact RX;rcases List.mem_cons.mp h with rfl|h;exact RY;rcases List.mem_cons.mp h with rfl|h;exact RZ;rcases List.mem_cons.mp h with rfl|h;exact R0;cases h
def ADm:L (Nat×L N3):=[(4,[]),(3,[]),(7,[]),(5,[]),(2,[]),(6,[]),(13,[]),(0,[]),(1,[]),(10,[]),(16,[]),(15,[]),(12,[]),(11,[]),(9,[]),(14,[]),(8,[]),(2,[(0,1,3)]),(18,[]),(1,[(0,0,3),(1,1,4)]),(17,[]),(0,[(0,1,2)]),(0,[(0,2,3)]),(7,[(1,0,2)]),(1,[(0,0,2),(1,1,4)]),(0,[(0,1,3)]),(1,[(0,0,3)]),(1,[(0,0,3),(3,4,2)]),(1,[(0,0,2)]),(0,[(0,1,3),(2,2,4)]),(0,[(0,2,1),(3,4,3)]),(1,[(0,3,2),(2,0,4)]),(1,[(1,1,2),(0,0,2)]),(1,[(1,1,2),(0,0,4)]),(1,[(2,3,2),(3,4,0)]),(1,[(3,1,2),(3,4,0)]),(1,[(0,2,3)]),(1,[(1,1,2)]),(1,[(2,0,1)]),(1,[(2,0,2)]),(1,[(3,1,2)]),(1,[(3,2,3)]),(2,[(2,1,3)]),(10,[(0,0,2)]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(2,0,4)]),(0,[(3,1,3),(3,4,2)]),(1,[(0,0,2),(2,1,4)]),(1,[(0,0,2),(3,1,2)]),(1,[(2,3,2),(1,4,1)]),(19,[]),(0,[(3,1,2)]),(0,[(3,1,3)]),(1,[(2,0,3)]),(1,[(3,1,3)]),(2,[(3,1,3)]),(7,[(1,0,1)]),(7,[(2,0,2)]),(10,[(0,1,2)]),(12,[(1,0,1)]),(0,[(0,2,3),(1,4,1)]),(0,[(2,2,1),(3,4,3)]),(0,[(3,1,2),(0,2,3)]),(1,[(0,0,3),(1,4,2)]),(1,[(0,0,3),(2,1,4)]),(1,[(0,0,3),(3,1,2)]),(1,[(0,2,3),(3,1,2)]),(1,[(1,1,2),(0,0,3)]),(1,[(1,1,2),(0,2,3)]),(2,[(3,3,1),(3,4,2)]),(1,[(0,0,3),(1,1,4),(0,0,5)]),(1,[(0,0,3),(1,1,4),(3,4,2)]),(1,[(1,1,2),(0,0,3),(0,0,4)]),(1,[(3,1,2),(3,4,0),(0,0,3)])]
def Ot:Tabs:=(ADm.map (mkCut true PP),[],[[]],[6,7,9,11,12,13,14,15,16,17,20,21,22,23,24,25,27],[0,1,2,3,4,5,8,10,18,19,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem AAP:TabsP true KH KD Ot:=mkTabsP (cutsGood RQ (by decide+kernel)) (by decide+kernel)
def AAN:LN:=[64,128,512,2048,4096,8192,16384,32768,65536,131072,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def AAO:LN:=[1,2,4,8,16,32,256,1024,262144,524288,67108864,268435456,536870912,1073741824,2147483648]
def XK:=toC16 Ot.cuts
def XL:=toC16 (Ot.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Mr:DagCfg true KH KD Te Ot 74 74 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) AAN AAO XK XL:=mkDagCfg KK AAP (by decide+kernel)
def Os:L LN:=[[2,0,1,3,6,5,9,10,4,7,11,13,12,15,8,17],[16,18,79,19,20,21,22,23,24,74,75,76,81,82,88,90],[94,96,14,25,26,27,77,78,80,83,84,85,86,87,89,91],[28,29,30,31,32,33,34,35,93,95,97,99,100,36,37,38],[39,40,41,42,43,44,45,46,47,48,49,92,98,106,113,50],[51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66],[67,68,69,70,71,72,73,101,102,103,104,105,107,108,109,110],[111,112,114,115,116,117,118,119,120,121,122,123]]
def Nz:=[Cd::BT::E1,[Cd,E,A,C,D,Dy],[A6,BS,E,A,C,G],[A6,E,A,C,EL,G],Bs::BW::E1,Bs::Fd,[Bs,E,A,C,D,Bz],DP::BS::E::FC,Al::BT::E::FC,[Al,E,C,D,G,ET],[Am,E,Df,A,D,G],[Am,E,A,Dt,D,G],BS::BW::E1,[BS,E,A,C,D,Bz],BS::E::IF,0xf0fcccc0f0fcccc::E::HL,BT::E::IN,0xfff0ccc0fff0ccc::Fd,0x3f330f003f330f00::Fd,E::Df::IG,[E,A,CQ,C,D,Bz],[E,A,J,Dt,D,G],[E,A,C,Cq,D,Bz],[E,A,C,0xf0ffc0ccf0ffc0cc,D,G],[E,A,C,0xf333f000f333f000,D,G],[E,J,Ds,Ai,D,G],E::J::IF]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem XN:LevelN true KD 5 Nz:=levelStep_fast (nl:=0) (nx:=[]) (decHints Os 37 [0x2fa6cb867c5b0900,0x91a2f681b2f90389,0xcb6482fd1f688090,0x42cb]) Mr (LevelN_nil true KD 4) rfl rfl (by decide+kernel)
def X4:=toC16 Nz
theorem XR:27=Nz.length:=rfl
def NA:=[Cd::A6::Fd,Cd::FZ,A6::Gx,Bs::HO,Bs::Fd,DP::E::AY::FC,Al::E::JA,Am::BW::Fd,[Am,E,A,C,D,G,Bz],BS::Gx,BS::Fd,[0xf0c0f0c0f0c0f0c,E,A,D,G],BT::FZ,BT::Fd,M::FZ,BW::FZ,BW::E::HL,BW::Hv,0x3333303033333030::E::FC,E::Df::E0,E::0xcc00ff00cc00ff00::E0,E::A::Do::FC,E::A::CQ::FC,E::A::J::AY::FC,E::A::J::IN,[E,A,J,C,D,G,Bz],[E,A,J,C,D,G,ET],E::A::Dr::FC,E::GQ,E::A::Ds::FC,[E,A,Ds,D,G],[E,A,AY,C,D,0xfff0ff00fff0ff00,G],[E,A,AY,C,D,Bz],E::A::0xf0f000f0f0f000f0::FC,E::A::Dt::FC,E::A::0xf0f0f000f0f0f000::FC,E::IE,[E,A,C,Cr,D,G],Hb,[E,A,C,I,D,Bz],[E,A,C,EL,D,G],[E,A,C,0xff00cc00ff00cc00,D,G],Jx,JB,E::GR,E::Dl::FC,E::J::IN,E::AY::IF,E::IN,E::IF]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem XO:LevelN true KD 6 NA:=levelStep_fast (nl:=27) (nx:=X4) (decHints Os 1096 [0xb300bbc100b137b1,0xa000b71511300b0f,0xb53513100beb391f,0x72b0c146b002f00,0x8228008d0e96d055,0x8d8d6d1001311355,0x54b25a5577ccdc6d,0xfb0f55b55b7c57c5,0x51c545a5b0fd0fd0,0xe71e42740e5b1f5,0x422f4779b75b777c,0xf270e42c7ec7471e,0xc000b538265b2001,0xd4fd2206c365b4f,0x7551c3c79b10b00,0x5531138228099790,0xc71d2d0e79b0110,0xe21e01e11e23e055,0x1e11e21e11e03e11,0x590752c4cacac7d3,0xd550110100182280,0x200b75eb57dacac7,0xf200b82006714811,0x232f5b671dd07211,0x580e0833553548,0x890fe0fe0f90f0e5,0x551d5334baa4b585,0x2fc1f511580e1833,0x33cc5445858a0e44,0x1e3be068e000fe2,0xe26cdcd690cd0969,0x5fcdd22800871173,0xe214476969090705,0x228118226b007141,0x7696909070554724,0x352281182e212144,0xe79b505095904753,0x57b555c285825280,0x10f4ba000b00b557,0x448b8b6715313154,0xc48252f5b6018442,0xf41f2b0ed4d22735,0xb09c0f90537eca12,0x442828111bc0f901,0x877e0551150053e1,0x100172f72878272,0x1b09690550051150,0x42e21161b1b2e690,0x153353e1242442e2,0xe161b1e61e21ea1e,0xe2421e1241e21e63,0x1be1f1e11ea1e11,0x9d2b9d2b71546b0b,0xe354ba84b8a82b9d,0x92b90e033d2d5c0,0x2bbd2bbd0e2b90bd,0x110711533a32828,0xe690ad096903377,0x4b0e24b2e26ad6ad,0xded033071170e232,0xb2b901b092b90330,0x3e14428482a28111,0x2e0951e033110330,0x101056c2828000b,0x12247e0750071150,0xe0101240e2410e2,0x2f2b7b0574533522,0x433dc5c35884a446,0x779790907072b113,0xbc717b15a37a2828,0x4490907633100133,0x3312206b070e2121,0xe0101282877e0331,0x90111bf1f3313312,0xfb507b0554282850,0x5428281e011005e1,0x6f0f1e63e25e13e0,0x479e21e36644f0f6,0x9b68b7767675e374,0x7a0e781e4778b0e7,0x6565744a1f400f4c,0xa0fdbdba0f5db5cb,0xe5a553c56b58a5a5,0x48b61e268b1e65a0,0xe21ea74473e23e64,0xb61e26db1e647475,0x6b10f1e256651e6d,0x5aa55e25aa5cb6b]) Mr XN XR rfl (by decide+kernel)
def X5:=toC16 NA
theorem XS:50=NA.length:=rfl
def NB:=[Cd::Fd,O::Fd,A6::Fd,IL,IM,Jw,M::Fd,S::Fd,BW::Fd,FZ,Gx,[E,A,C,Aa,D,G],HO,[E,A,C,D,ER,G],Gk,[E,A,C,D,G,Bz],Jy,Jz]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem XP:LevelN true KD 7 NB:=levelStep_fast (nl:=50) (nx:=X5) (decHints Os 1037 [0xe33b03033993300,0x31310e3bb3383232,0xf02b00a0a1e073f,0x302b0b00b50f005,0xeb0fba2e32ea00a3,0xe39303e31e0330,0xe3883323c3f21e3,0xa40e18c3313f3030,0xf72b70f72b2b747,0x114a4a41e32b7117,0x31e13e37117a2e34,0x120e13b01e1991e1,0x3f0e133e1ab1180e,0x101b051f004040a,0x41b01b02e171f1,0xb00c102e11e41e14,0xe13b01e1995e10e,0x1c2f0e100e180e12,0x1b61f1b1b1e48c2e,0x51e11e453353e10e,0xe033e153351e1533,0x1802022e092e03b0,0x43f0e030e0ab000e,0x41e042e00b0119e0,0x100e1001c42c4411,0x802028e017171e0,0xce0bb00d2f01013e,0x335a80fa80f5e00b,0xe2991e2533537e05,0xd21210e282e23b01,0x6001e2a0e230e2e,0x6060660440f0040f,0x403c1e282e203e2,0xe240e24a4a0a0a,0xe282240e200e20e1,0x681f1e61e240e230,0x20e13e21e6441144,0x214141ea41141e21,0xe203e23b01e2991e,0x28225c21210e2dd0,0x64460f6660f1e61e,0xd34e285e28253356,0x34d55a334c51c443,0x9ab9700400b05a3,0xe09c0ab00973b9c0,0xb00b0ab70119c9c0,0xc84f3fd3f211f840,0x441143c40044278d,0xf6c70e00e13d400f,0xe1012d1d37310,0xb0a017170fb0fd,0x953b5d009bb90b0,0xb0b00b5d005d0bb0,0xb04fe3f2a855030b,0xba4ba004b2587b84,0xc50e34c5321f35a4,0xfd0e0fcec15103f6,0x25335000e30e00c0,0xe063e02e2023e01e,0x202282e288e20221,0x2a0e2121253f25e0,0x2b747a44a4a2230e,0x950797052b20f78c,0x4a453358c71120f7,0xf35411425842a85a,0xcbc063f6c54d5331,0xe10e35335711705c,0x61b1e682e2110e32,0x1e69192e13b104e1,0xe282123e121281e2,0x102e1f2f1e2f2e11,0x1130e1a5e11ea0d,0x9102e13b104e17e,0x1011e422e182e15e,0xe1b3f5e11e0103e,0xf6630f1e61e2113,0xe292e2021e366443,0x2c4400f4e234e281,0x302e223f21e321f3,0x10e21283f21e331f,0xe31eade00bce0232,0x1f020e02080801,0x1093f01e34e033e,0xb2b1b1b1e403010e,0xe13b1011e33e10e1,0x1811e31e11e49192,0x2e133f11e31e122e,0x135e13110]) Mr XO XS rfl (by decide+kernel)
def X6:=toC16 NB
theorem XT:18=NB.length:=rfl
def XM:=[Fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem XQ:LevelN true KD 8 XM:=levelStep_fast (nl:=18) (nx:=X6) (decHints Os 36 [0x5e93b993b1e98998,0x83d81c82d8dc80d8,0xeb4cfccc0c3cec2c,0xbcfb4d1d7b]) Mr XP XT rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADn:LowN true KH KD 9:=lowSearch KK XQ (by decide+kernel)
def LG:Nat:=552534864015589256
def Ms:LN:=[0,1,2,3,4]
def Tf:L N3:=[(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem Ou:baseOK LG Ms Tf=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Yc:SliceProp true Ms LG (1085102592571150095,7,[3,0,1,4],false):=mkSlice (w:=0) Ou Lw Py (by decide+kernel)
def PQ:L SliceD:=[(1085102592571150095,7,[3,0,1,4],false)]
theorem R1:∀ s ∈ PQ,SliceProp true Ms LG s:=fun s h=>by unfold PQ at h;rcases List.mem_cons.mp h with rfl|h;exact Yc;cases h
def ADo:L (Nat×L N3):=[(0,[])]
def Ov:Tabs:=(ADo.map (mkCut true PQ),[],[[]],[3,7,8,9,10,11,12,13,14,15,17,19,21,23,24,25,26],[0,1,2,4,5,6,16,18,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem AAS:TabsP true Ms LG Ov:=mkTabsP (cutsGood R1 (by decide+kernel)) (by decide+kernel)
def AAQ:LN:=[8,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,16777216,33554432,67108864]
def AAR:LN:=[1,2,4,16,32,64,65536,262144,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def X7:=toC16 Ov.cuts
def X8:=toC16 (Ov.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem X9:DagCfg true Ms LG Tf Ov 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) AAQ AAR X7 X8:=mkDagCfg Ou AAS (by decide+kernel)
def ADq:L LN:=[[0]]
def Ya:=[Fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yb:LevelN true LG 7 Ya:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADq 2 [0x1cfe0]) X9 (LevelN_nil true LG 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADp:LowN true Ms LG 8:=lowSearch Ou Yb (by decide+kernel)
def KI:Nat:=4390161501926522016
def KS:LN:=[0,1,2,3,4]
def Tg:L N3:=[(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem KU:baseOK KI KS Tg=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Ys:SliceProp true KS KI (12297829382473034410,7,[2,1,3,4],false):=mkSlice (w:=1) KU Lw Py (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yt:SliceProp true KS KI (6148914691236517205,7,[1,3,2,4],false):=mkSlice (w:=0) KU Lb PB (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yu:SliceProp true KS KI (14757395258967641292,6,[0,3,4,2],false):=mkSlice (w:=2) KU MI SL (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yv:SliceProp true KS KI (18446462603027742720,6,[0,1,2,3],false):=mkSlice (w:=16) KU K9 MQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yw:SliceProp true KS KI (9838263505978427528,5,[2,3,4],false):=mkSlice (w:=3) KU L1 NI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yx:SliceProp true KS KI (281470681808895,4,[2,3,1,0],false):=mkSlice (w:=0) KU NK SC (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yy:SliceProp true KS KI (6124988953138320640,4,[1,2,4],false):=mkSlice (w:=8) KU KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yz:SliceProp true KS KI (4919131752989213764,4,[3,4,2],false):=mkSlice (w:=2) KU KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem YA:SliceProp true KS KI (5787213827046133840,4,[3,1,4],false):=mkSlice (w:=4) KU K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem YB:SliceProp true KS KI (13889313184910721216,4,[0,3,4],false):=mkSlice (w:=6) KU KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem R4:SliceProp true KS KI (12249977906276641280,4,[1,2,4],false):=mkSlice (w:=9) KU KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem R5:SliceProp true KS KI (6148820867675914240,4,[1,2,3],false):=mkSlice (w:=16) KU K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem R6:SliceProp true KS KI (17361376567555522560,4,[0,1,3],false):=mkSlice (w:=20) KU KR KT (by decide+kernel)
def PT:L SliceD:=[(12297829382473034410,7,[2,1,3,4],false),(6148914691236517205,7,[1,3,2,4],false),(14757395258967641292,6,[0,3,4,2],false),(18446462603027742720,6,[0,1,2,3],false),(9838263505978427528,5,[2,3,4],false),(281470681808895,4,[2,3,1,0],false),(6124988953138320640,4,[1,2,4],false),(4919131752989213764,4,[3,4,2],false),(5787213827046133840,4,[3,1,4],false),(13889313184910721216,4,[0,3,4],false),(12249977906276641280,4,[1,2,4],false),(6148820867675914240,4,[1,2,3],false),(17361376567555522560,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem R3:∀ s ∈ PT,SliceProp true KS KI s:=fun s h=>by unfold PT at h;rcases List.mem_cons.mp h with rfl|h;exact Ys;rcases List.mem_cons.mp h with rfl|h;exact Yt;rcases List.mem_cons.mp h with rfl|h;exact Yu;rcases List.mem_cons.mp h with rfl|h;exact Yv;rcases List.mem_cons.mp h with rfl|h;exact Yw;rcases List.mem_cons.mp h with rfl|h;exact Yx;rcases List.mem_cons.mp h with rfl|h;exact Yy;rcases List.mem_cons.mp h with rfl|h;exact Yz;rcases List.mem_cons.mp h with rfl|h;exact YA;rcases List.mem_cons.mp h with rfl|h;exact YB;rcases List.mem_cons.mp h with rfl|h;exact R4;rcases List.mem_cons.mp h with rfl|h;exact R5;rcases List.mem_cons.mp h with rfl|h;exact R6;cases h
def ADu:L (Nat×L N3):=[(9,[]),(6,[]),(2,[]),(5,[]),(3,[]),(4,[]),(12,[]),(0,[]),(6,[(0,0,2)]),(1,[]),(7,[]),(8,[]),(4,[(0,0,1)]),(3,[(0,1,3)]),(10,[]),(4,[(2,0,1)]),(4,[(0,1,2)]),(4,[(2,1,2)]),(8,[(0,1,2)]),(4,[(2,0,2)]),(11,[]),(4,[(1,1,2)]),(4,[(3,1,2)]),(6,[(2,0,2)]),(4,[(0,0,2)]),(3,[(2,1,3)]),(1,[(0,0,3),(3,4,2)]),(12,[(0,1,2)]),(6,[(0,0,2),(3,3,1)]),(1,[(0,0,3)]),(3,[(3,1,3)]),(1,[(0,0,3),(0,0,1)]),(1,[(0,0,3),(3,4,1)]),(6,[(2,1,2)]),(1,[(0,1,2),(0,0,3)]),(1,[(0,1,2),(0,0,3),(0,0,1)]),(0,[(0,0,2)]),(1,[(0,1,2)]),(3,[(1,1,3)]),(10,[(0,0,2)]),(12,[(2,1,2)]),(1,[(0,0,1),(3,4,2)]),(1,[(0,1,3),(2,2,4)]),(1,[(0,0,1),(0,0,3),(3,5,1)]),(1,[(0,0,3),(0,2,1),(2,0,5)]),(6,[(0,1,2)]),(0,[(3,0,3),(3,4,2)]),(1,[(0,1,2),(0,0,1)]),(1,[(0,2,1),(0,4,3)]),(1,[(0,2,1),(2,0,4)]),(1,[(0,2,1),(3,4,3)]),(1,[(2,0,3),(0,1,2)]),(0,[(0,2,3)]),(1,[(0,0,1)]),(1,[(0,1,3)]),(6,[(3,0,1)]),(0,[(0,2,3),(2,0,4)]),(1,[(0,0,1),(0,4,3)]),(1,[(0,0,1),(3,4,3)]),(1,[(0,1,3),(2,0,4)]),(1,[(0,2,1),(0,0,4)]),(1,[(0,0,3),(0,2,1),(1,4,5)]),(1,[(0,0,3),(3,4,2),(0,2,1)]),(1,[(0,0,1),(0,0,3),(0,2,1),(1,5,6)]),(1,[(2,0,3)]),(9,[(0,1,2)]),(0,[(0,0,2),(0,4,3)]),(0,[(0,0,2),(3,4,3)]),(1,[(0,0,3),(0,4,1)]),(1,[(0,0,3),(0,4,2)]),(1,[(0,1,3),(0,0,3)]),(1,[(3,1,2),(0,0,3)]),(2,[(2,2,1),(3,4,3)]),(4,[(3,2,0),(3,3,1)]),(1,[(0,0,1),(0,0,3),(3,5,2)]),(1,[(0,0,1),(3,4,2),(0,0,3)]),(1,[(0,0,1),(3,4,2),(0,2,1)]),(1,[(0,0,3),(0,1,3),(2,0,5)]),(1,[(0,0,3),(3,4,1),(0,2,1)]),(1,[(0,0,3),(3,4,2),(0,5,1)]),(1,[(0,0,3),(3,4,2),(3,5,1)]),(0,[(0,0,3)]),(0,[(3,0,2)]),(0,[(3,0,3)]),(1,[(0,0,2)]),(1,[(0,2,3)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(9,[(3,1,2)]),(0,[(3,0,2),(3,4,3)]),(1,[(0,1,3),(0,1,2)]),(1,[(0,2,3),(0,0,3)]),(1,[(2,0,3),(3,1,2)]),(2,[(1,1,2),(0,1,2)]),(2,[(3,2,1),(3,4,3)]),(3,[(2,1,3),(3,4,2)]),(4,[(3,2,0),(1,3,1)]),(6,[(1,0,1),(0,0,2)]),(1,[(0,0,1),(0,0,3),(0,5,2)]),(1,[(0,0,1),(0,2,1),(2,0,5)]),(1,[(0,0,1),(0,4,2),(0,0,3)]),(1,[(0,0,1),(0,4,3),(3,5,2)]),(1,[(0,0,1),(3,4,3),(0,0,3)]),(1,[(0,0,1),(3,4,3),(3,5,2)]),(1,[(0,0,3),(0,1,3),(2,2,5)]),(1,[(0,0,3),(0,4,1),(3,5,2)]),(1,[(0,0,3),(3,4,2),(3,5,0)]),(1,[(0,1,3),(2,0,4),(3,5,2)]),(1,[(0,2,1),(0,4,3),(3,5,2)]),(1,[(0,0,1),(0,0,3),(3,5,2),(0,2,1)]),(1,[(0,0,1),(0,0,3),(3,5,2),(0,6,1)]),(1,[(0,0,1),(3,4,2),(0,0,3),(0,2,1)]),(1,[(0,0,3),(3,4,2),(0,2,1),(2,0,6)])]
def Ow:Tabs:=(ADu.map (mkCut true PT),[],[[]],[7,10,11,12,13,15,19,21,22,23,27,29],[3,4,6,9,17,20,25,31])
set_option maxHeartbeats 0 in
theorem AA7:TabsP true KS KI Ow:=mkTabsP (cutsGood R3 (by decide+kernel)) (by decide+kernel)
def AA5:LN:=[128,1024,2048,4096,8192,32768,524288,2097152,4194304,8388608,134217728,536870912]
def AA6:LN:=[8,16,64,512,131072,1048576,33554432,2147483648]
def Ye:=toC16 Ow.cuts
def Yf:=toC16 (Ow.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Le:DagCfg true KS KI Tg Ow 113 113 255 12 8 256 (ofL [72340172838076673,269488144]) (ofL [1152921504606846975,68719476735]) AA5 AA6 Ye Yf:=mkDagCfg KU AA7 (by decide+kernel)
def Mt:L LN:=[[0,1,3,5,8,6,4,12,2,11,18,13,16,17,10,22],[14,15,26,23,19,24,113,9,116,21,25,114,7,27,28,44],[119,31,32,115,122,124,126,140,33,34,41,117,120,121,123,125],[127,128,132,147,29,35,60,118,129,134,139,170,30,36,37,38],[39,40,42,43,50,130,133,135,136,137,141,144,145,151,163,167],[20,45,46,47,48,49,51,131,138,143,148,150,154,155,156,157],[162,174,175,176,177,52,53,54,56,57,58,59,61,62,63,69],[72,142,149,152,153,158,159,160,161,166,168,172,178,181,64,65],[66,67,68,70,71,73,74,75,76,77,78,79,80,146,164,165],[169,171,173,179,180,182,184,185,188,189,194,55,81,82,83,84],[85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100],[101,102,103,104,105,106,107,108,109,110,111,112,183,186,187,190],[191,192,193,195,196,197,198]]
def ND:=[[N,Cj,E,AV],[Al,AR,E,AV],[AR,E,Bc,AV],[E,Dh,C,AV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yh:LevelN true KI 3 ND:=levelStep_fast (nl:=0) (nx:=[]) (decHints Mt 2 [0xa3c]) Le (LevelN_nil true KI 2) rfl rfl (by decide+kernel)
def YC:=toC16 ND
theorem Yn:4=ND.length:=rfl
def NE:=[[CB,N,AR,E,D],[N,AR,E,D,AV],[N,Cj,E,Ab,D],[N,E,BI,C,AV],[N,E,Ab,CR,D],[C4,E,Ab,CR,D],C4::I1,[Al,AR,E,Ab,D],[Al,AR,E,D,G],[Al,A7,E,Ab,C],[Al,E,Ab,C,AV],C7::H1,[AR,0x3c3cfcfc3c3cfcfc,E,Ab,D],[AR,E,Y,Ab,J],[AR,E,Ab,Bc,D],[AR,E,A,J,AV],[AP,E,Y,Ab,J],[Cj,E,A,C,AV],[A7,E,Y,Eo,C],[A7,E,CN,Ab,C],[A7,E,Ab,C,Bc],C9::H1,[E,Dg,Y,Ab,C],[E,Y,Ab,Dm,C],[E,Y,Ab,EB,C],[E,Y,Ab,C,CW],[E,Y,C,CW,G],E::Dh::F7,[E,Ab,C,Bc,AV],[E,Ab,C,0xf3c0f300f3c0f300,D],[E,Ab,C,0xfc30fcf0fc30fcf0,D],[E,A,Dn,C,AV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yi:LevelN true KI 4 NE:=levelStep_fast (nl:=4) (nx:=YC) (decHints Mt 57 [0xbdb4bb3ca8c3c3ca,0xe7f030c0c08f0e4b,0xca18caa5d7fa4a0a,0xf33abb3cdbf7f450,0x33f333f33f431350,0x3c007f17f8cadb4]) Le Yh Yn rfl (by decide+kernel)
def YD:=toC16 NE
theorem Yo:32=NE.length:=rfl
def NF:=[DK::Fd,0xc0cccc00c0cccc::Fd,0xc0f0f000c0f0f0::Fd,CB::N::I1,CB::AR::E1,Ce::E::Y::FC,Ce::I1,[A6,A7,E,Ab,A,C],[A6,A7,E,A,C,G],A6::H1,[A6,E,Y,Ab,C,G],Bs::FJ,Bs::E::IG,AQ::AR::E1,[N,AR,E,Ab,D],N::A7::I1,N::E::BI::F7,[N,E,Ab,C,D,AV],C4::Fd,Al::E::As::FC,[Al,E,Y,J,C,G],Al::E::Y::FC,[Al,E,Ab,J,C,D],Al::I1,Al::E::Ab::FC,0xccccccc0ccccccc::Fd,C7::FJ,C7::Fd,AR::Hw,[AR,E,Ab,0xcccc0c0ccccc0c0c,C,D],[AR,E,Ab,A,J,D],AR::E::IG,[AR,E,A,C,D,AV],0x30f0303030f03030::Fd,[AP,E,As,A,D,G],AP::Hw,[AP,E,Y,A,J,G],AP::E::IG,[AP,E,A,AY,D,G],Cj::FJ,Cj::Fd,A7::H1,A7::Hw,[A7,E,Y,Ab,C,G],[A7,E,Ab,A,J,C],[A7,E,A,J,C,G],C8::Hw,C9::FJ,C9::Fd,E::As::Y::F7,E::0xc000c0c0c000c0c0::E0,E::0xc000ccccc000cccc::E0,E::0xc000f0f0c000f0f0::E0,E::CI::Y::F7,[E,CI,A,C,D,AV],E::Dg::Ab::Gh,E::Dg::E0,E::BI::Y::F7,E::BI::CM::Gh,[E,BI,A,C,AV],[E,Y,Ab,Eo,C,D],[E,Y,Ab,J,C],[E,Y,Ab,J,C,D],[E,Y,Ab,J,C,G],[E,Y,Ab,AY,C,D],[E,Y,Ab,C,I,D],[E,Y,Ab,C,AV],[E,Y,Ab,C,AV,G],E::CM::F7,E::CM::HL,E::Dh::E0,E::CN::F7,E::CN::Ab::FC,[E,Ab,A,Dm,C,D],[E,Ab,A,Dn,C,D],[E,Ab,A,J,C,AV],[E,Ab,A,Dr,C,D],[E,Ab,A,CR,C,D],[E,Ab,A,CR,D],[E,Ab,A,EB,C,D],[E,Ab,A,C,CW,D],[E,Ab,C,Bc,D],E::A::Dm::FC,E::A::Dn::FC,E::A::0xf0303030f0303030::FC,[E,A,C,CW,D,G]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yj:LevelN true KI 5 NF:=levelStep_fast (nl:=32) (nx:=YD) (decHints Mt 616 [0xd03b305cdcdc0206,0xbb3cfb10abbfb40,0xf1b22661e0441b8b,0x1547d22e4f0e1be4,0x6b4044d0f0033434,0xb300550e0446b0e4,0x1dc87fcc0345140,0xe04d03c6105c7fdc,0x3b9b3ba5d07ba0,0xf0bb0ca9b0ea9ba,0x3b30cc43b3b0f41,0x363f0f0f40f4db8c,0x4c4c05c113db0c3b,0x40e4c70074c037f7,0x4c70e074c71e0664,0x60f2d4c669c3d1d0,0xf0613ac05f604320,0xb4fa4ac0be1f3405,0xaa009babc059bb4f,0x6d23f7b23f240a7f,0xf152d23f7b11bc1d,0xf06d50ca3c001f40,0xc4fc4f0e034fc006,0x4ffc01ddd4f1dd6b,0xca0f97fcc0342c6d,0x80f0e32b57f318,0x2b80f42b4c0fac44,0x434c1f2b480f480f,0x5a0b30e480f2b406,0xb67f0f4f019cf4f0,0x47f43013ed050434,0x7fa43077f2010e07,0x452a1005ed455ab2,0x1b44331c0fe6f503,0xf2e421218b0142b6,0xd6f42a0f28b24450,0x1f64eb4314eb44db,0xd373ad7aad47404c,0xfdd5e05500ad043a,0xad7443404bc0acd1,0xa0bfd501ad3a40e0,0x611b4342c0556ab,0xe4141eb144eb40b,0xe0f42b44b34343eb,0x444b0e422440b314,0xe46b4cc130223e0,0xd41e066440e0446b,0x603450f2c1615b47,0xb01f0a4f15f43d0f,0x4153d6d2a4144f00,0x53f5c050f43415c0,0x24450f2e4121210d,0x443144cd53f228b,0x1f604313f13fe0f5,0xaa0e7a4740e07a7d,0xb0ff0f10f40f5d0,0x7f0a4f15f130313e,0xfd1313f0b]) Le Yi Yo rfl (by decide+kernel)
def YE:=toC16 NF
theorem Yp:86=NF.length:=rfl
def NG:=[C2::A6::E1,C2::I0,CB::FJ,[CC,E,A,J,C,G],CC::Gx,Ce::HO,Ce::Fd,[A6,E,Y,A,C,G],A6::FJ,A6::HP,Bs::HO,Bs::Fd,AQ::JC,AQ::FJ,AQ::E::HL,N::I1,Al::FZ,Al::Fd,BT::FZ,BT::Fd,AR::FJ,AR::HP,AR::Fd,AP::JD,AP::Fd,A7::FJ,A7::HP,A7::Fd,C8::JD,C8::Fd,E::As::Y::E0,E::As::A::JA,E::As::E0,E::CI::Ab::Gh,E::CI::E0,E::H::FA,E::BI::Y::E0,E::BI::Ab::Gh,E::BI::E0,Hw,E::Y::Ab::FC,E::Y::A::JA,[E,Y,A,J,C,G],E::Y::A::AY::FC,E::Y::FA,E::CM::E0,E::CN::E0,E::Ab::Gm,E::Ab::A::JA,E::Ab::HL,E::Ab::FR,[E,Ab,A,C,D,AV],[E,Ab,A,C,D,AV,G],E::A::CQ::JA,E::A::CQ::FC,[E,A,J,C,I,D,G],E::A::Dr::FC,E::GQ,[E,A,BN,C,G],E::A::EA::FC,[E,A,C,Cq,D],[E,A,C,Bc,D,G],JB,[E,A,C,D,0xff330000ff330000,G],[E,A,C,0xff0fff00ff0fff00,G]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yk:LevelN true KI 6 NG:=levelStep_fast (nl:=86) (nx:=YE) (decHints Mt 1737 [0x3b3b8b0e50055656,0xb0e08b1e03b336b3,0xb00c6f8b0e6b0e06,0x733b0e5656050e08,0xb1f0733bb1f3b3,0xe08b3e0b1fb1f0e7,0xe23b422332208b2,0x8f48f20e02224f4b,0x2444b2e412121425,0x144db4b40e20d24b,0xe137101152e00e,0x622151fbfb013e01,0x3f1b610fb60f1ab,0xbb2213318bfb0e2,0x1b018b6006a8f0,0xd03f0e1b03f0e1b1,0xbfb8b21b5c21b1bc,0x110b011e031e18bf,0xd0550e010e01e15b,0xf2433433b44009c3,0xe04b5f042e02428,0x594f1e40e040446b,0xe04009c40e01d40,0x662c5f02188f133b,0x10e53d2d194f15b2,0xc52270fd2f70f05b,0xbb133d2f31170fd,0xdc100160062218f0,0xd5ac70fd2f5570f5,0x131f001dc0e52254,0x20e022423256286f,0x5f00224f4b20e01e,0x2444b2e41212162e,0xf292445540e2bc26,0x116220e0220e02a5,0x625261f61f0e551f,0x8e06007b34e050e2,0x1e33e0303a1e3f5f,0x6ddba0fdd5d2e03a,0xfb0f07d0ea1f74e0,0x726626e07d1331c0,0xf00ed00a1f70e070,0x1660f60f00d0fe0,0x212315520e90f64f,0x21120100135f00,0x5290f64f0e590f22,0x9b33b47b25225252,0x4fd026063f4e0433,0x9b0a7b7ba9ba38f4,0xf0e02057b9b007b0,0xe1f0f0f5d1e00d11,0x7b7b9b1e060033b0,0x1339b3117b025502,0x98f11cc026051e0,0xa7b9b007b09b0a4e,0x1bc50e02001f3e05,0xf08d6bfcfc6b0e03,0x1336b311fc73ff1,0xfc06b26622e08d1e,0x21f002f1e0fc6b00,0x3b47c0e32b42c2c0,0xfd6002b06610f44,0x47c0e47c2b22f3f0,0xb42422b10f7c1e2b,0xf2b2b12f22f2b6d2,0x2b06600613b31d42,0x32b12210f32f227c,0x5f00cc6006117c0e,0xb47c4002b1140225,0x422da3f1e2b7c1e2,0xb24bf2f4b0101624,0x2100112310bb3f0,0xf4b22002112045f0,0x20b20b2f2f0e4bf2,0xed07bd71320b220b,0xf00ebd71752f8d00,0x731bd137317d0002,0x620e08d07dbd70e0,0x3b2432322c2c0026,0xb0e0ab0a43f2a0e2,0x3f242025020043fa,0xe3f00241f22e02c,0xb0e0ab0a21213231,0xd3f11202025243fa,0x4f10bb023b3255e0,0x2bcd61be2f1b1354,0xe23b24323200f20b,0x274f1b1b474f0e40,0x22b283f0025c1b0e,0xfdd1b2204f420b,0xb4e2f4212132311b,0x293f0021b2e2f1b1,0x6c3e30e240b0e22b,0xe3006c0e36c2e37b,0x460b675f00f336c6,0xe3f0e0f1f1e052f,0xf22f485f400ff0f0,0xe309c4062f72f12,0x6c2e36c36c351f6c,0xb00f1e0161612e3,0x32f1195fb3f660b6,0x4f00b092f3d82f00,0x81f71131741e0b41,0x71172f1ed002f2e0,0x1f01381f373981f1,0xf005573f6e01008,0xb0b010062f82f00b,0x2621f02552ab9ab0,0x21b1315b0b2c192f,0x4e10b14fcd026060,0x11025f0031f3e15b,0x24b112000b0265f0,0xb0e10ba5f20b24f,0xe10e01101e135b11,0xc5f010e026626e00,0x73404ec72c100b5f,0xe700ec0433bec43,0x1f0fd278f205ecec,0xd0fc0f2e042fd5fe,0x42e040062f72f1e0,0xc2b8f2ecec3b3170,0x82fe0f0a3f101f0c,0x320a929225526625,0xe02b6fab0e051f25,0x2f0e0522e0261f29,0x84f0e42252520209,0x4f1b23b2432321b4,0x520e120120102628,0x21b14f05c21b2025,0xb2e4141eb1620ac0,0xb40f33b443432e4e,0x2b4204f4211f41fe,0x464485f4eba0feb4,0x4068f4d5f040606,0x695f2b123b315b22,0xf54f1706602240f0,0x1323152554d60e91,0x291f54f0e561f212,0xe25225252520d1f0,0x260602a6f17115b0,0xf031f1e156e154d0,0x110115e5f53f50c1,0x71f3151221120020,0x1f71f990e0931913,0x521e02112de01e97,0x900e971f991e025,0x255200fe025523e,0x5e01100102e1011e,0xf1f6f01026622e01,0xf9925523e092e060,0x9525204fe00e996,0xe979319137310e,0x15526627e0f5f54e,0xc023e1321e150e,0x1021010152050252,0x201b025e15b5e121,0xe1021010108c021b,0x7e13e012e00e120,0x1e106fe]) Le Yj Yp rfl (by decide+kernel)
def YF:=toC16 NG
theorem Yq:65=NG.length:=rfl
def NH:=[C2::E1,CC::Fd,A6::Fd,IL,N::Fd,IM,Jw,JC,JD,FJ,HP,FZ,Gx,HO,Gk]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yl:LevelN true KI 7 NH:=levelStep_fast (nl:=65) (nx:=YF) (decHints Mt 845 [0x80082e60068681e6,0xe0334f4e30034f33,0x187e10bb00c08081,0x160e10e004f11e01,0x11002e1001182f0e,0x1e0111e05e131e13,0xd0110db10880881,0xe1cb1e1fb1e10fb0,0xf11b3f11e01e132,0x172f0e160e10e02,0x76f4e15b11001e10,0xd9c01101d11e02e1,0x50511e0110bb502,0xe1a3f10109e151e1,0xb8e162e155f10100,0xbc21e14b554d9e15,0xe120e65d21e120e6,0x6e0cb11e0331e063,0x50e060e062f0e01,0xae02e391e33e032e,0xe0331e01e5ae06d5,0x661e020fae0cb11,0xe066f012e075f51e,0xfe0515119126f112,0x331e015151e0102,0xf1e092f1ce0cb11e,0x93e092e060065f00,0x6fe026620e936f9,0x2e03032e01026626,0x4e02e346f1e33e03,0x60e08d0e010e011f,0x4d55f1f04fe082e0,0x133cbb2f111e311,0xe31133100b2f1180,0x1f0e1313131b2f10,0xe0e0fd0f1e011fe,0xff0f60b60b21f73f,0xf93f88000e13e063,0xd1022f12f8088083,0xe0b142f00b032f01,0x3388003839d1e310,0x25f86839d4e3009d,0xd1f8c35f02fb0f00,0xf808083f806d0800,0xcb9d12e31202d0c3,0xe3009d3388003832,0xd2868321e63239d4,0x45f21f2c0fed1e08,0xf805082e0ccfd121,0xf00660e800808093,0x660052f209c0d3,0x117001bc21e631f2,0x137cb30f11320f37,0x9120f910030f30f1,0x151130f30f9120f1,0xe0a0fdd0011f01f7,0xfd3f0db1022f12f3,0xe3f0e00e100c50c3,0xe1007dc1f656541f,0x910e51f3f0505000,0x51f532153512ab00,0x56f916fab90e5005,0x55008d220e692ab,0x66052f200d032f3e,0xe055121541f20e60,0xe62000e60e05050,0x15c2f115b15b15d2,0x13a2f35b11a2f5b1,0x2f1a2f1132cbc2f1,0x1f21b55f1f21611c,0xb1142f025ccd01b2,0xd0541f220e631f21,0x62662511f3f02ac3,0xe012e0110e62e10e,0x13012e0cb0103e13,0x1e1019e0106fe01e,0x60e050]) Le Yk Yq rfl (by decide+kernel)
def YG:=toC16 NH
theorem Yr:15=NH.length:=rfl
def Yg:=[Fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ym:LevelN true KI 8 Yg:=levelStep_fast (nl:=15) (nx:=YG) (decHints Mt 48 [0x31c1c3cb1c1c3883,0x661c3cb1c1c31c1c,0xc3d80c82d80d81d3,0x4dcd8c5dac8bb689,0xdb66bc5c66]) Le Yl Yr rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADv:LowN true KS KI 9:=lowSearch KU Ym (by decide+kernel)
def LH:Nat:=574484895682329336
def Mu:LN:=[0,1,2,3,4]
def Th:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem Ox:baseOK LH Mu Th=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem YM:SliceProp true Mu LH (1085102592571150095,7,[0,3,4,1],false):=mkSlice (w:=0) Ox Lb PB (by decide+kernel)
def PU:L SliceD:=[(1085102592571150095,7,[0,3,4,1],false)]
theorem R7:∀ s ∈ PU,SliceProp true Mu LH s:=fun s h=>by unfold PU at h;rcases List.mem_cons.mp h with rfl|h;exact YM;cases h
def ADw:L (Nat×L N3):=[(0,[])]
def Oy:Tabs:=(ADw.map (mkCut true PU),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,19,20,21,22,23,24,25,26],[0,1,2,8,10,16,17,18,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem ABa:TabsP true Mu LH Oy:=mkTabsP (cutsGood R7 (by decide+kernel)) (by decide+kernel)
def AA8:LN:=[8,16,32,64,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864]
def AA9:LN:=[1,2,4,256,1024,65536,131072,262144,134217728,268435456,536870912,1073741824,2147483648]
def YH:=toC16 Oy.cuts
def YI:=toC16 (Oy.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem YJ:DagCfg true Mu LH Th Oy 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) AA8 AA9 YH YI:=mkDagCfg Ox ABa (by decide+kernel)
def ADy:L LN:=[[0]]
def YK:=[Fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem YL:LevelN true LH 7 YK:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADy 2 [0x1efe0]) YJ (LevelN_nil true LH 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADx:LowN true Mu LH 8:=lowSearch Ox YL (by decide+kernel)
def KA:Nat:=4547858394547550408
def KB:LN:=[0,1,2,3,4,5]
def Qe:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,8,24),(5,0,32)]
set_option maxHeartbeats 0 in
theorem KC:baseOK KA KB Qe=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Sm:SliceProp true KB KA (18446462603027742720,9,[0,3,5,1,2],false):=mkSlice (w:=16) KC KM ADd (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Sn:SliceProp true KB KA (18374966859414961920,9,[0,4,5,2,1],false):=mkSlice (w:=8) KC KQ ADl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem So:SliceProp true KB KA (281470681808895,9,[3,0,1,2,5],false):=mkSlice (w:=0) KC KK ADn (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Sp:SliceProp true KB KA (4294967295,9,[0,3,1,2,4],false):=mkSlice (w:=0) KC KU ADv (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Sq:SliceProp true KB KA (6148914691236517205,8,[3,4,5,2,1],false):=mkSlice (w:=0) KC Ox ADx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Sr:SliceProp true KB KA (12297829382473034410,8,[3,4,5,1,2],false):=mkSlice (w:=1) KC Ou ADp (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Ss:SliceProp true KB KA (280375465148160,7,[0,2,1,5],false):=mkSlice (w:=8) KC K6 Pi (by decide+kernel)
set_option maxHeartbeats 0 in
theorem St:SliceProp true KB KA (2863311530,7,[1,3,2,4],false):=mkSlice (w:=1) KC Lw Py (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Su:SliceProp true KB KA (1095216660735,7,[1,0,5,2],false):=mkSlice (w:=0) KC K3 NW (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Sv:SliceProp true KB KA (71776119077928960,7,[1,0,5,2],false):=mkSlice (w:=16) KC K3 NW (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qk:SliceProp true KB KA (1431655765,7,[2,3,4,1],false):=mkSlice (w:=0) KC Lb PB (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Ql:SliceProp true KB KA (18446744069414584320,6,[2,1,0,4,3],true):=mkSlice (w:=32) KC On ADf (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qm:SliceProp true KB KA (12249977906276641280,6,[4,5,1,2],false):=mkSlice (w:=9) KC MG SH (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qn:SliceProp true KB KA (4278255360,6,[0,2,4,1],false):=mkSlice (w:=8) KC MI SL (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qo:SliceProp true KB KA (5787213827046133840,6,[3,4,5,1],false):=mkSlice (w:=4) KC Ma ACC (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qp:SliceProp true KB KA (93823560602965,6,[3,5,2,1],false):=mkSlice (w:=0) KC K9 MQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qq:SliceProp true KB KA (17361376567555522560,6,[0,3,5,1],false):=mkSlice (w:=20) KC LP S7 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qr:SliceProp true KB KA (4294901760,6,[0,3,1,2],false):=mkSlice (w:=16) KC K9 MQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qs:SliceProp true KB KA (1085102592571150095,5,[1,3,4,5,0],false):=mkSlice (w:=0) KC Op ADi (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qt:SliceProp true KB KA (4919131752989213764,5,[3,4,5,2],false):=mkSlice (w:=2) KC NM ACq (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qu:SliceProp true KB KA (11574427654092267680,5,[3,4,5,1],false):=mkSlice (w:=5) KC Oj ADa (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qv:SliceProp true KB KA (14699973487531969536,5,[0,4,5,2],false):=mkSlice (w:=10) KC LQ Oh (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qw:SliceProp true KB KA (187647121205930,5,[3,1,2,5],false):=mkSlice (w:=1) KC MK SQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qx:SliceProp true KB KA (6148820867675914240,5,[3,5,1,2],false):=mkSlice (w:=16) KC ML SU (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qy:SliceProp true KB KA (12297641735351828480,5,[3,5,1,2],false):=mkSlice (w:=17) KC ME SA (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qz:SliceProp true KB KA (14757170082422194176,5,[0,3,5,2],false):=mkSlice (w:=18) KC LQ Oh (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QA:SliceProp true KB KA (12297829379609722880,5,[3,4,1,2],false):=mkSlice (w:=33) KC MJ SN (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QB:SliceProp true KB KA (3435973836,5,[0,2,3,4],false):=mkSlice (w:=2) KC N2 ACP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QC:SliceProp true KB KA (18374966855136706560,5,[1,2,0,4],true):=mkSlice (w:=40) KC MP S4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QD:SliceProp true KB KA (281470681743360,5,[2,1,0,3],true):=mkSlice (w:=32) KC MH SJ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QE:SliceProp true KB KA (2852170240,5,[1,2,4],false):=mkSlice (w:=9) KC L1 NI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QF:SliceProp true KB KA (1080880403494997760,4,[4,1,5,0],false):=mkSlice (w:=8) KC LL MN (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QG:SliceProp true KB KA (1085086035472220160,4,[3,1,5,0],false):=mkSlice (w:=16) KC LL MN (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QH:SliceProp true KB KA (18446462598732840960,4,[2,1,0,3],true):=mkSlice (w:=48) KC MM SX (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QI:SliceProp true KB KA (365072220245,4,[5,2,1],false):=mkSlice (w:=0) KC K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QJ:SliceProp true KB KA (876173328588,4,[0,2,5],false):=mkSlice (w:=2) KC KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QK:SliceProp true KB KA (1030792151280,4,[1,0,5],false):=mkSlice (w:=4) KC Lf LU (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QL:SliceProp true KB KA (1347440720,4,[1,3,4],false):=mkSlice (w:=4) KC KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QM:SliceProp true KB KA (4899991162510656512,4,[4,5,2],false):=mkSlice (w:=10) KC La LI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QN:SliceProp true KB KA (4919056694140731392,4,[3,5,2],false):=mkSlice (w:=18) KC La LI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QO:SliceProp true KB KA (88304527626320,4,[3,1,5],false):=mkSlice (w:=4) KC KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QP:SliceProp true KB KA (5787125522518507520,4,[3,5,1],false):=mkSlice (w:=20) KC La LI (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QQ:SliceProp true KB KA (11574251045037015040,4,[3,5,1],false):=mkSlice (w:=21) KC Lf LU (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QR:SliceProp true KB KA (93458488382720,4,[2,5,1],false):=mkSlice (w:=8) KC KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QS:SliceProp true KB KA (186916976765440,4,[1,2,5],false):=mkSlice (w:=9) KC KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QT:SliceProp true KB KA (57420895262343168,4,[0,2,5],false):=mkSlice (w:=18) KC KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QU:SliceProp true KB KA (1145324612,4,[2,3,4],false):=mkSlice (w:=2) KC K2 K4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QV:SliceProp true KB KA (2694881440,4,[1,3,4],false):=mkSlice (w:=5) KC KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QW:SliceProp true KB KA (1426085120,4,[2,4,1],false):=mkSlice (w:=8) KC KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QX:SliceProp true KB KA (12249977903424471040,4,[4,2,1],false):=mkSlice (w:=41) KC KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QY:SliceProp true KB KA (3422604288,4,[0,2,4],false):=mkSlice (w:=10) KC KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QZ:SliceProp true KB KA (2863267840,4,[1,3,2],false):=mkSlice (w:=17) KC KL KP (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Q0:SliceProp true KB KA (187647121162240,4,[3,1,2],false):=mkSlice (w:=33) KC OZ Sb (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Q1:SliceProp true KB KA (3435921408,4,[0,2,3],false):=mkSlice (w:=18) KC KR KT (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Q2:SliceProp true KB KA (280375465082880,4,[1,2,0],true):=mkSlice (w:=40) KC NC PR (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Q3:SliceProp true KB KA (64424509455,3,[1,5,0],false):=mkSlice (w:=0) KC K5 Lg (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Q4:SliceProp true KB KA (1095216660480,3,[2,0,1],true):=mkSlice (w:=32) KC K5 Lg (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Q5:SliceProp true KB KA (12297641732488560640,3,[3,1,2],false):=mkSlice (w:=49) KC Nb Pr (by decide+kernel)
def O8:L SliceD:=[(18446462603027742720,9,[0,3,5,1,2],false),(18374966859414961920,9,[0,4,5,2,1],false),(281470681808895,9,[3,0,1,2,5],false),(4294967295,9,[0,3,1,2,4],false),(6148914691236517205,8,[3,4,5,2,1],false),(12297829382473034410,8,[3,4,5,1,2],false),(280375465148160,7,[0,2,1,5],false),(2863311530,7,[1,3,2,4],false),(1095216660735,7,[1,0,5,2],false),(71776119077928960,7,[1,0,5,2],false),(1431655765,7,[2,3,4,1],false),(18446744069414584320,6,[2,1,0,4,3],true),(12249977906276641280,6,[4,5,1,2],false),(4278255360,6,[0,2,4,1],false),(5787213827046133840,6,[3,4,5,1],false),(93823560602965,6,[3,5,2,1],false),(17361376567555522560,6,[0,3,5,1],false),(4294901760,6,[0,3,1,2],false),(1085102592571150095,5,[1,3,4,5,0],false),(4919131752989213764,5,[3,4,5,2],false),(11574427654092267680,5,[3,4,5,1],false),(14699973487531969536,5,[0,4,5,2],false),(187647121205930,5,[3,1,2,5],false),(6148820867675914240,5,[3,5,1,2],false),(12297641735351828480,5,[3,5,1,2],false),(14757170082422194176,5,[0,3,5,2],false),(12297829379609722880,5,[3,4,1,2],false),(3435973836,5,[0,2,3,4],false),(18374966855136706560,5,[1,2,0,4],true),(281470681743360,5,[2,1,0,3],true),(2852170240,5,[1,2,4],false),(1080880403494997760,4,[4,1,5,0],false),(1085086035472220160,4,[3,1,5,0],false),(18446462598732840960,4,[2,1,0,3],true),(365072220245,4,[5,2,1],false),(876173328588,4,[0,2,5],false),(1030792151280,4,[1,0,5],false),(1347440720,4,[1,3,4],false),(4899991162510656512,4,[4,5,2],false),(4919056694140731392,4,[3,5,2],false),(88304527626320,4,[3,1,5],false),(5787125522518507520,4,[3,5,1],false),(11574251045037015040,4,[3,5,1],false),(93458488382720,4,[2,5,1],false),(186916976765440,4,[1,2,5],false),(57420895262343168,4,[0,2,5],false),(1145324612,4,[2,3,4],false),(2694881440,4,[1,3,4],false),(1426085120,4,[2,4,1],false),(12249977903424471040,4,[4,2,1],false),(3422604288,4,[0,2,4],false),(2863267840,4,[1,3,2],false),(187647121162240,4,[3,1,2],false),(3435921408,4,[0,2,3],false),(280375465082880,4,[1,2,0],true),(64424509455,3,[1,5,0],false),(1095216660480,3,[2,0,1],true),(12297641732488560640,3,[3,1,2],false)]
set_option maxHeartbeats 0 in
theorem Qf:∀ s ∈ O8,SliceProp true KB KA s:=fun s h=>by unfold O8 at h;rcases List.mem_cons.mp h with rfl|h;exact Sm;rcases List.mem_cons.mp h with rfl|h;exact Sn;rcases List.mem_cons.mp h with rfl|h;exact So;rcases List.mem_cons.mp h with rfl|h;exact Sp;rcases List.mem_cons.mp h with rfl|h;exact Sq;rcases List.mem_cons.mp h with rfl|h;exact Sr;rcases List.mem_cons.mp h with rfl|h;exact Ss;rcases List.mem_cons.mp h with rfl|h;exact St;rcases List.mem_cons.mp h with rfl|h;exact Su;rcases List.mem_cons.mp h with rfl|h;exact Sv;rcases List.mem_cons.mp h with rfl|h;exact Qk;rcases List.mem_cons.mp h with rfl|h;exact Ql;rcases List.mem_cons.mp h with rfl|h;exact Qm;rcases List.mem_cons.mp h with rfl|h;exact Qn;rcases List.mem_cons.mp h with rfl|h;exact Qo;rcases List.mem_cons.mp h with rfl|h;exact Qp;rcases List.mem_cons.mp h with rfl|h;exact Qq;rcases List.mem_cons.mp h with rfl|h;exact Qr;rcases List.mem_cons.mp h with rfl|h;exact Qs;rcases List.mem_cons.mp h with rfl|h;exact Qt;rcases List.mem_cons.mp h with rfl|h;exact Qu;rcases List.mem_cons.mp h with rfl|h;exact Qv;rcases List.mem_cons.mp h with rfl|h;exact Qw;rcases List.mem_cons.mp h with rfl|h;exact Qx;rcases List.mem_cons.mp h with rfl|h;exact Qy;rcases List.mem_cons.mp h with rfl|h;exact Qz;rcases List.mem_cons.mp h with rfl|h;exact QA;rcases List.mem_cons.mp h with rfl|h;exact QB;rcases List.mem_cons.mp h with rfl|h;exact QC;rcases List.mem_cons.mp h with rfl|h;exact QD;rcases List.mem_cons.mp h with rfl|h;exact QE;rcases List.mem_cons.mp h with rfl|h;exact QF;rcases List.mem_cons.mp h with rfl|h;exact QG;rcases List.mem_cons.mp h with rfl|h;exact QH;rcases List.mem_cons.mp h with rfl|h;exact QI;rcases List.mem_cons.mp h with rfl|h;exact QJ;rcases List.mem_cons.mp h with rfl|h;exact QK;rcases List.mem_cons.mp h with rfl|h;exact QL;rcases List.mem_cons.mp h with rfl|h;exact QM;rcases List.mem_cons.mp h with rfl|h;exact QN;rcases List.mem_cons.mp h with rfl|h;exact QO;rcases List.mem_cons.mp h with rfl|h;exact QP;rcases List.mem_cons.mp h with rfl|h;exact QQ;rcases List.mem_cons.mp h with rfl|h;exact QR;rcases List.mem_cons.mp h with rfl|h;exact QS;rcases List.mem_cons.mp h with rfl|h;exact QT;rcases List.mem_cons.mp h with rfl|h;exact QU;rcases List.mem_cons.mp h with rfl|h;exact QV;rcases List.mem_cons.mp h with rfl|h;exact QW;rcases List.mem_cons.mp h with rfl|h;exact QX;rcases List.mem_cons.mp h with rfl|h;exact QY;rcases List.mem_cons.mp h with rfl|h;exact QZ;rcases List.mem_cons.mp h with rfl|h;exact Q0;rcases List.mem_cons.mp h with rfl|h;exact Q1;rcases List.mem_cons.mp h with rfl|h;exact Q2;rcases List.mem_cons.mp h with rfl|h;exact Q3;rcases List.mem_cons.mp h with rfl|h;exact Q4;rcases List.mem_cons.mp h with rfl|h;exact Q5;cases h
def ACg:L (Nat×L N3):=[(14,[]),(21,[]),(12,[]),(16,[]),(35,[]),(19,[]),(11,[]),(18,[]),(31,[]),(28,[]),(38,[]),(27,[]),(8,[]),(34,[]),(13,[]),(36,[]),(30,[]),(15,[]),(37,[]),(7,[]),(4,[]),(20,[]),(40,[]),(26,[]),(25,[]),(50,[]),(1,[]),(29,[]),(55,[]),(10,[]),(3,[]),(32,[]),(46,[]),(6,[]),(24,[]),(42,[]),(9,[]),(0,[]),(23,[]),(39,[]),(41,[]),(12,[(0,2,3)]),(2,[]),(49,[]),(22,[]),(3,[(0,2,3)]),(47,[]),(1,[(0,3,4)]),(7,[(0,0,2)]),(17,[]),(10,[(0,0,3)]),(8,[(0,0,3)]),(30,[(0,0,1)]),(34,[(0,1,2)]),(54,[]),(8,[(0,0,3),(1,1,4)]),(33,[]),(48,[]),(35,[(1,0,1)]),(56,[]),(46,[(0,1,2)]),(53,[]),(1,[(3,3,4)]),(37,[(0,1,2)]),(0,[(0,3,4)]),(2,[(0,2,3)]),(12,[(2,2,3)]),(36,[(1,0,1)]),(44,[]),(45,[]),(8,[(3,2,3)]),(1,[(0,4,3),(1,0,5)]),(5,[(3,3,4)]),(3,[(3,2,3)]),(8,[(2,0,2)]),(10,[(0,1,2),(0,0,3)]),(14,[(2,0,3)]),(38,[(1,0,1)]),(8,[(1,1,2)]),(0,[(0,3,4),(1,0,5)]),(14,[(0,0,3)]),(10,[(2,1,2),(0,0,3)]),(2,[(0,2,3),(1,1,5)]),(3,[(2,2,3)]),(4,[(2,0,1)]),(0,[(3,3,4)]),(1,[(0,4,3),(2,0,5)]),(1,[(0,4,3),(1,5,2)]),(10,[(0,0,1),(0,0,3)]),(8,[(2,3,2),(1,4,1)]),(10,[(0,1,2),(0,0,1),(0,0,3)]),(8,[(3,1,3)]),(1,[(3,2,3)]),(12,[(1,2,3)]),(8,[(0,0,3),(1,1,4),(0,0,5)]),(52,[]),(10,[(0,1,2)]),(10,[(0,0,1)]),(43,[]),(2,[(3,2,3)]),(8,[(2,0,3)]),(14,[(3,0,3)]),(7,[(3,0,2)]),(8,[(2,0,1)]),(10,[(2,1,2)]),(12,[(3,2,3)]),(3,[(0,1,4),(0,2,3)]),(1,[(3,2,4)]),(12,[(1,2,3),(0,2,3)]),(51,[]),(16,[(1,2,3)]),(30,[(2,0,1)]),(0,[(0,3,4),(1,5,2)]),(0,[(0,3,4),(2,0,5)]),(1,[(2,3,2),(3,5,4)]),(30,[(1,0,1)]),(50,[(1,0,1)]),(2,[(1,1,3),(0,2,5)]),(3,[(0,1,3),(0,2,3)]),(8,[(0,0,3),(1,4,2)]),(1,[(1,3,4)]),(1,[(2,3,4)]),(1,[(3,3,4),(0,3,4)]),(2,[(0,2,3),(1,5,4)]),(2,[(0,2,3),(2,1,5)]),(3,[(0,1,4),(0,1,3),(0,2,3)]),(40,[(2,0,1)]),(1,[(1,3,2),(0,4,5)]),(5,[(3,3,4),(0,3,4)]),(10,[(0,1,2),(0,0,1)]),(3,[(1,2,3)]),(36,[(3,1,2)]),(8,[(0,0,3),(2,1,4)]),(2,[(2,2,4)]),(16,[(3,2,3)]),(3,[(2,1,4),(0,2,3)]),(1,[(2,0,3)]),(2,[(1,2,4)]),(2,[(2,2,3)]),(2,[(2,3,4)]),(2,[(1,2,4),(0,3,5)]),(2,[(2,3,4),(3,5,2)]),(8,[(1,1,2),(0,0,3)]),(57,[]),(37,[(2,1,2)]),(1,[(1,2,3),(0,3,4)]),(8,[(2,3,2),(3,4,0)]),(0,[(2,4,2),(1,5,0)]),(2,[(1,3,4),(0,2,5)]),(0,[(3,2,3)]),(0,[(3,2,4)]),(1,[(1,2,4)]),(1,[(1,4,2),(0,3,5)]),(2,[(0,2,3),(1,1,5),(0,2,6)]),(2,[(1,2,3)]),(36,[(3,0,1)]),(0,[(1,3,2),(0,4,5)]),(0,[(2,4,2),(3,5,3)]),(2,[(2,3,4),(1,5,1)]),(10,[(0,0,1),(2,3,4)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(2,[(3,1,2)]),(3,[(0,1,3)]),(3,[(0,1,4)]),(2,[(2,2,4),(0,2,3)]),(10,[(0,3,0),(0,4,1)]),(2,[(1,1,2)]),(2,[(1,1,4)]),(3,[(2,1,2)]),(30,[(3,0,1)]),(0,[(2,4,2),(3,5,0)]),(1,[(0,3,4),(0,0,4)]),(2,[(1,1,4),(0,2,3)]),(2,[(1,2,4),(3,1,5)]),(10,[(0,3,0),(3,4,1)]),(1,[(0,4,3),(2,0,5),(1,5,2)]),(2,[(0,2,3),(2,1,5),(1,5,4)]),(2,[(1,3,4)]),(3,[(2,1,4)]),(10,[(0,1,3)]),(40,[(1,0,1)]),(0,[(0,3,4),(2,5,2)]),(1,[(2,0,4),(0,3,4)]),(2,[(1,1,2),(0,5,3)]),(3,[(0,1,4),(2,2,3)]),(3,[(0,2,3),(0,5,1)]),(0,[(0,3,4),(2,0,5),(1,5,2)]),(1,[(2,0,4),(0,4,3),(1,5,6)]),(8,[(0,0,2)]),(0,[(1,3,2),(3,0,5)]),(3,[(0,2,3),(3,5,1)]),(0,[(1,0,2)]),(0,[(3,0,3)]),(2,[(3,1,3)]),(3,[(0,1,2)]),(42,[(3,1,2)]),(2,[(2,2,4),(2,2,3)]),(3,[(0,1,4),(0,1,3)]),(3,[(2,1,3),(0,2,3)]),(1,[(0,4,3),(1,4,3),(3,5,6)]),(0,[(0,0,3)]),(0,[(0,0,4)]),(0,[(2,0,3)]),(2,[(1,1,3)]),(0,[(1,3,2),(0,0,5)]),(1,[(3,4,3),(1,5,1)]),(2,[(0,2,3),(3,1,2)]),(3,[(0,1,4),(2,1,2)]),(3,[(3,2,1),(3,5,3)]),(3,[(0,2,3),(3,5,1),(0,1,4)]),(3,[(3,2,1),(3,5,3),(0,1,4)]),(0,[(1,0,3)]),(0,[(3,0,4)]),(14,[(1,0,3)]),(2,[(2,2,4),(3,5,3)]),(3,[(0,3,1),(2,2,5)]),(3,[(2,1,4),(2,2,3)]),(12,[(3,2,3),(1,4,0)]),(1,[(0,0,4)]),(10,[(2,0,3)]),(1,[(1,3,4),(0,3,4)]),(1,[(1,4,2),(0,0,5)]),(1,[(2,3,2),(3,5,0)]),(1,[(3,3,4),(2,3,4)]),(2,[(1,1,3),(3,2,5)]),(0,[(0,3,4),(1,0,5),(0,3,6)]),(10,[(0,3,0),(3,4,1),(0,1,2)]),(1,[(2,0,4)]),(3,[(2,1,3)]),(35,[(2,0,1)]),(0,[(2,0,3),(1,5,2)]),(1,[(2,0,3),(0,3,4)]),(1,[(2,4,3),(1,5,2)]),(1,[(1,3,2),(0,4,5),(2,0,6)]),(0,[(2,0,2)]),(1,[(0,0,3)]),(39,[(1,0,1)]),(0,[(3,2,4),(0,3,4)]),(1,[(1,0,3),(0,3,4)]),(1,[(1,4,2),(3,3,5)]),(1,[(2,0,3),(1,5,2)]),(1,[(2,0,4),(1,5,2)]),(3,[(2,2,3),(0,1,3)]),(3,[(3,3,1),(3,5,2)]),(7,[(3,0,2),(0,0,2)]),(0,[(2,3,4)]),(35,[(1,0,2)]),(53,[(1,0,1)]),(0,[(0,3,4),(0,0,3)]),(0,[(0,3,4),(3,0,4)]),(0,[(2,0,3),(0,3,4)]),(1,[(2,4,3),(2,5,2)]),(2,[(1,1,4),(3,2,3)]),(2,[(3,1,2),(3,5,3)]),(3,[(3,2,3),(3,5,4)]),(5,[(3,3,4),(3,5,1)]),(0,[(0,3,4),(2,5,2),(1,6,0)]),(3,[(0,1,4),(2,2,3),(0,1,3)]),(3,[(0,2,3),(0,5,1),(3,6,2)]),(42,[(0,1,2)]),(0,[(0,3,4),(3,0,5)]),(0,[(1,0,2),(0,3,4)]),(0,[(1,0,2),(3,2,3)]),(0,[(1,0,3),(0,5,4)]),(1,[(0,0,4),(1,5,3)]),(1,[(0,0,4),(3,5,3)]),(1,[(2,0,4),(1,5,3)]),(1,[(2,0,4),(3,5,3)]),(1,[(3,2,3),(3,3,4)]),(3,[(0,3,1),(0,2,5)]),(8,[(0,0,2),(2,1,4)]),(0,[(0,3,4),(1,0,5),(1,5,2)]),(0,[(0,3,4),(2,4,2),(1,6,0)]),(1,[(0,0,4),(1,5,3),(0,4,3)]),(6,[(0,1,2)]),(7,[(1,0,2)]),(15,[(3,1,3)]),(0,[(2,0,3),(3,5,4)]),(1,[(3,2,3),(2,0,3)]),(2,[(2,3,4),(1,5,2)]),(3,[(2,2,3),(3,5,1)]),(30,[(3,0,1),(1,3,2)]),(0,[(0,0,3),(0,3,4),(1,0,6)]),(0,[(0,3,4),(2,5,2),(3,6,3)]),(0,[(1,0,2),(0,3,4),(2,6,2)]),(0,[(2,0,3),(0,3,4),(1,0,6)]),(0,[(2,4,2),(1,5,0),(3,5,3)]),(1,[(1,0,3)]),(17,[(3,1,3)]),(30,[(2,0,2)]),(37,[(0,0,2)]),(37,[(2,0,2)]),(0,[(3,3,4),(3,5,0)]),(1,[(3,4,3),(1,5,2)]),(2,[(3,2,3),(1,5,4)]),(7,[(3,0,2),(3,4,3)]),(8,[(0,0,2),(1,1,4)]),(8,[(0,0,3),(3,1,2)]),(10,[(0,1,2),(2,0,3)]),(10,[(0,1,3),(0,0,3)]),(10,[(2,1,2),(2,0,3)]),(35,[(2,0,1),(1,3,2)]),(37,[(2,0,2),(2,1,3)]),(0,[(2,4,2),(3,5,0),(3,5,3)]),(1,[(1,2,3),(2,0,3),(0,3,4)]),(1,[(2,4,3),(1,3,2),(0,4,6)]),(3,[(2,2,3),(3,5,1),(0,1,4)]),(7,[(3,0,2),(1,4,3),(0,1,5)])]
def M4:Tabs:=(ACg.map (mkCut true O8),[],[[]],[7,11,12,14,15,19,22,23,24,26,28,32,35,36,40,42,43,45,48,50,51,52,57,59,60],[8,9,10,16,17,18,20,21,30,31,37,41,46,47,49,54,55,63])
set_option maxHeartbeats 0 in
theorem YV:TabsP true KB KA M4:=mkTabsP (cutsGood Qf (by decide+kernel)) (by decide+kernel)
def YT:LN:=[128,2048,4096,16384,32768,524288,4194304,8388608,16777216,67108864,268435456,4294967296,34359738368,68719476736,1099511627776,4398046511104,8796093022208,35184372088832,281474976710656,1125899906842624,2251799813685248,4503599627370496,144115188075855872,576460752303423488,1152921504606846976]
def YU:LN:=[256,512,1024,65536,131072,262144,1048576,2097152,1073741824,2147483648,137438953472,2199023255552,70368744177664,140737488355328,562949953421312,18014398509481984,36028797018963968,9223372036854775808]
def Se:=toC16 M4.cuts
def Sf:=toC16 (M4.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem KE:DagCfg true KB KA Qe M4 309 309 262143 25 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,281476050456576,4398063288384,18014467229220865,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) YT YU Se Sf:=mkDagCfg KC YV (by decide+kernel)
def KN:L LN:=[[1,0,4,2,10,3,8,5,9,6,11,7,15,18,16,22],[13,28,25,12,14,32,35,19,23,21,27,48,41,17,45,51],[43,47,60,50,40,46,53,24,29,52,55,34,31,39,20,54],[26,58,63,59,62,61,70,67,36,73,66,74,57,75,72,84],[81,86,30,82,83,89,94,33,87,44,88,90,38,79,78,64],[96,71,114,91,99,100,97,106,116,65,85,103,49,56,104,102],[126,110,76,95,101,119,112,93,117,118,127,132,113,122,137,166],[120,123,124,125,128,129,130,133,146,365,42,111,139,140,141,330],[331,135,328,359,92,105,107,144,152,325,329,80,134,138,309,332],[121,159,310,315,317,347,367,451,108,148,151,153,162,318,333,364],[366,145,147,158,164,167,174,177,312,313,334,336,342,346,388,391],[472,136,142,154,161,165,175,176,186,316,326,337,339,341,345,376],[379,398,487,488,544,696,168,171,172,200,327,335,344,349,350,361],[371,381,384,393,397,399,413,448,449,456,461,491,536,109,163,169],[179,182,184,188,194,321,322,340,343,352,353,354,368,369,377,378],[380,382,383,386,387,392,410,412,424,450,464,473,492,519,522,526],[527,535,541,542,545,562,570,734,37,98,156]]
def Mx:=[[H,Dj,J,A3],[Dj,C,D,DC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Sg:LevelN true KA 3 Mx:=levelStep_fast (nl:=0) (nx:=[]) (decHints KN 4 [0xde0df4b7d7c]) KE (LevelN_nil true KA 2) rfl rfl (by decide+kernel)
def Sw:=toC16 Mx
theorem Sj:2=Mx.length:=rfl
def My:=[[DI,P,H,J,A3],[DJ,P,D3,A,D],0x2a2a2a2a2aeaeaea::HJ,[M,CF,C,Dz,AN],[Ec,E,H,Aj,AN],[E,H,Eq,Aj,AN],[H,Dj,C,D,A3],[H,A,J,A3,DG],[A,0xeaeaeaeaea2a2a2a,C,D,A3],[A,C,D,DC,DG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Sh:LevelN true KA 4 My:=levelStep_fast (nl:=2) (nx:=Sw) (decHints KN 17 [0xe7c7b7cbcde0df4b,0x35f4b75fd40df3b0,0xde0df35fd40df10f,0x75f]) KE Sg Sj rfl (by decide+kernel)
def Sx:=toC16 My
theorem Sk:10=My.length:=rfl
def Mz:=[0xc0c0c0::P::HJ,[Q,N,Bd,A,J,I],[DI,P,H,C,D,A3],[DJ,P,H,A,D,A3],[CA,A,B1,C,AN],[CA,A,C,AN,Cx],N::H::K::Hx,[P,Ae,H,A,C,A3],P::D3::HJ,P::0xc0c0c0c0c0000000::HJ,[P,H,A,J,A3],[P,A,C,D,A3,DC],M::CF::Ag::G0,M::Ec::E::G0,M::E::Eq::G0,[M,E,C,Dz,AN],[M,H,X,K,Aj,F],[B8,H,A,K,I,F],[B8,A,K,I,F],[Ae,A,K,C,I,AK],[CF,E,A,B1,C,Aj],0x7575757575303030::JE,E::H::X::HM,[E,H,Ak,Aj,F],E::H::HM,[E,A,B1,C,Aj,EW],E::A::0xcfcfcfcfcf8a8a8a::G0,[E,A,J,C,Cu,Z],[E,B1,C,DB,AN],[Af,H,A,Aj,F],Af::H::Hx,[Af,A,C,Aj,AC],H::X::K::HM,H::X::K::Ht,[H,Bb,A,K,Aj,F],[H,A,K,J,I,AM],[H,A,K,J,I,AK],[H,A,K,Bq,I,F],H::A::K::HM,[H,A,C,D,A3,DG],H::K::C::HM,[H,K,Bq,I,F],H::K::HM,[H,K,Ai,I,F,Aw],X::K::JF,Aq::AU::FD]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem O9:LevelN true KA 5 Mz:=levelStep_fast (nl:=10) (nx:=Sx) (decHints KN 226 [0xdf4b4b45bec731df,0xb75f4bbc7c35f221,0x1b6b5e20e7c5b7c5,0x5b7c8d6b6b226b1b,0xb1b0e6b5e27c5b8d,0xbecbcecbcec221b6,0xf75f5bec7c4b82f5,0xdf1e4bec4b5bec95,0x7c0e4be7f4becd40,0xf0ebc7cbcec10fbc,0x6fbcde0df35fd40d,0x7f0dfbc5bec5b3b2,0x31df7c7be6fd6f7b,0xf7c1e2bcbc27c7ca,0x7c7b221e6d440dd6,0x6b6b446644b0f47c,0xf7b0e6b66007b7c,0x1b447c441b4b0f4b,0xb6b3e26b6b3e7c1e,0xbb66b6bbbbb66226,0x6b7cd5f661e6b7c6,0x22f67c63e6b7c66b,0x3e4bb44bb1e46b6b,0xb82f26f5b10f0e42,0x44e7f85fd40dfec3,0xb7d7d4b4b4bc4b0f,0xf4b0f7c7c1e41e4,0xd7c1eb0f7c7cb0fb,0]) KE Sh Sk rfl (by decide+kernel)
def Pd:=toC16 Mz
theorem Pb:46=Mz.length:=rfl
def MR:=[BQ::P::EX,[A5,U,E,A,D,G,AH],[A5,U,E,A,D,G,A4],A5::U::Ie,A5::U::If,[A5,U,E,C,D,G,AC],[A5,U,E,C,D,G,A4],A5::U::Fg,Ac::Ig,[Ac,U,E,A,D,G,R],Ac::U::AW::E7,Ac::U::Fg,Ac::H9,Ac::Hy,[Ac,E,A,C,Cs,F],[Cc,E,An,A,C,I,Z],[Q,O,P,A,C,D,R],Q::N::Bd::IG,Q::N::Bd::FR,Q::N::G5,[Q,N,E,A,J,I,AH],[Q,N,E,A,J,I,Z],Q::P::Ae::E5,Q::P::Fi,[Q,P,A,C,I,D,R],[Q,P,A,C,D,G,Ca],[Q,U,E,C,D,G,R],Q::JG,Q::H9,[Q,E,H,A,J,I,R],Q::HQ,[W,U,E,A,D,G,R],W::H9,W::JH,[W,E,An,A,C,I,Z],[W,E,A,C,Aj,AC],[W,E,A,C,D,AB,Z],W::Af::Ih,[O,M,H,X,K,D,F],[O,U,H,A,K,D,F],[O,U,A,K,D,F],O::CG::E6,O::H::A::CP::GG,[O,H,A,K,C,D,A1],[O,H,A,K,C,D,AK],[CA,M,A,C,AN],0xcacaca00cacaca::HR,0xcfcfcf00c0c0c0::HR,C3::JI,C3::IH,DN::GH,AA::HQ,AA::A::AL::I2,DO::H::Gn,N::Bd::Gl,N::E::H::Jr,N::JH,N::E::H::Ht,N::E::A::Jr,N::Af::Gl,N::HQ,N::JJ,N::H::K::FP,N::FO,Al::Aq::AU::EY,0xeee0eee0aea0aea::Gc,CD::Ii,Ad::S::H::FM,Ad::S::X::Gy,Ad::BE::X::Gy,Ad::Ae::H::FM,Ad::Ae::FM,Ad::JJ,Ad::CK::E5,BU::BD::Aq::E5,DT::H::Gn,0x22ee22ee2aea2aea::Gc,[P,Ae,H,A,Bv,C,I],[P,Ae,H,A,C,I,AK],P::JG,P::Ae::JK,[P,H,A,Bv,J,I],P::HQ,P::Fi,P::H::A::Jr,[P,H,A,J,I,AK],P::H::HJ,P::H::FD,P::FO,P::JL,[P,A,C,BO,I,F],BV::H::Gn,BV::Gn,BV::Fa,M::CF::JE,M::Ag::E::G0,M::Ag::Ij,M::E::En::Ik,M::E::Ak::Ik,[M,E,A,C,Aj,AN,EW],[M,E,C,Aj,Dz,F],[M,E,C,DB,AN],M::Af::FL,[M,H,X,Ay,K,D,F],M::H::X::K::H2,M::H::X::K::G1,[M,H,A,K,Aj,F],M::X::Ay::I3,M::En::Ij,M::A::K::Ik,DU::Gr,AP::Il,S::Ag::H::FM,S::E::H::A8::Gy,S::Af::Ak::E5,S::JM,S::Aq::Jg,BD::Aq::Jg,BD::Jg,DX::F5,BE::JM,DZ::Il,DZ::X::GI,[B8,E,H,A,I,F],B8::Gr,B8::Fg,U::Bd::E7,U::Da::GB,U::Da::E7,U::Da::A::GJ,[U,E,A,Aj,F],[U,E,A,D,G,A4,R],[U,E,Ay,C,D,F,A4],[U,E,C,I,D,F,A4],U::E::Gs,U::E::JF,[U,E,C,D,G,A4,R],U::AW::GB,U::AW::E7,U::Af::GB,U::Af::E7,U::H::JN,U::Gr,U::0xc2c2c2c2c2c2c2c2::Fg,U::X::Fg,U::Fw,U::JN,U::Fg,U::A::K::GJ,U::JO,U::JP,Ae::Ag::H::FM,Ae::Ag::GW,[Ae,E,H,A,C,I,AK],Ae::E::H::A8::Gy,Ae::HS,Ae::AW::E5,Ae::JM,Ae::X::GW,Ae::X::FM,JG,Ae::A::K::Hr,Ae::GX,A9::G5,Au::JH,Bd::Jh,At::H3,CG::EZ,[Be,E,An,A,I,F],Ag::HQ,Ag::JJ,Az::Fi,Az::H3,Eg::H3,B0::Fi,AJ::H3,Cn::FL,E::BH::A::G0,E::H::X::Gl,E::H::X::I2,E::H::X::Hc,E::H::Bb::Gl,E::H::Ak::Gl,E::H::Ak::I2,E::H::Ak::G1,[E,H,A,J,I,F,AH],[E,H,A,J,I,AM],[E,H,A,J,I,AK],[E,H,A,Bq,I,F],[E,H,A,Bj,D,G,R],E::H::A8::I2,E::H::K::FD,[E,H,C,Ai,I,F,R],[E,H,Bq,I,F],E::H::Hc,E::H::Av::Hx,[E,H,Ai,I,F,Aw],E::An::Ak::E5,[E,An,A,C,I,A1],[E,An,A,C,AB,F],[E,An,A,AB,F],E::X::A::C::HM,E::X::C::HM,E::X::FD,E::X::JF,[E,Aq,A,C,EK,I,F],E::Aq::FD,E::A::B1::Ik,[E,A,B1,C,Aj,F,AN],E::A::B1::G0,[E,A,Bf,Aj,F],[E,A,AL,Aj,F],[E,A,J,AF,C,I,Z],[E,A,J,C,AB,F,Z],[E,A,J,C,Cu,F],[E,A,AF,C,Cs,AN],E::A::Ao::Ik,[E,A,Ao,Aj,F],[E,A,C,BO,I,F,R],E::A::C::HM,[E,A,C,Bj,D,G,R],[E,A,C,Aj,F,Cx],[E,A,C,Aj,DE],[E,A,C,Aj,AC,AN],[E,A,C,Aj,AN,Cx],[E,A,C,Cs,Cu,F],[E,A,C,D,AB,F,0xffffffff00c0c0c0],[E,A,C,D,AB,Z,Cx],[E,A,C,D,Cu,Z],BG::FL,AW::Fi,AW::H::A::Hz,Eh::H3,Af::Fi,Af::H::A::G1,Af::H::FP,Af::H3,Af::Ih,Af::FK,[Af,A,C,D,AG,AC],0xaaeaeaeaaaeaeaea::FK,As::GX,H::X::FO,H::X::Co::GI,H::X::0xcfc8cfc8cfc8cfc8::GI,H::X::Bm::GI,H::X::K::HA,H::X::K::I2,H::X::K::Hc,H::X::K::IP,H::Bb::A::K::G1,[H,A,Dq,C,D,G,AK],H::A::CP::E8,HQ,H::A::K::Jr,[H,A,K,J,I,F,Aw]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P1:LevelN true KA 6 MR:=levelStep_fast (nl:=46) (nx:=Pd) (decHints KN 2651 [0x2b2b12b1204bb1e1,0xd0d6601f801f47d,0xb6266b2667b64466,0x7b67b67b22f6b6b7,0x5b5b660d0d667b6b,0xb6b7b6266b2667b6,0xb7b6b7b67b67b4d6,0x75f8d875f4661b47,0x5b6075f07b027b56,0x6cd3b611664467c,0xb67c63b7b806487b,0xc10f84b57d17c3b3,0x6b7b6006618f7c67,0xb67b7c6b6b661b66,0xc61b47b6b6b7b661,0x66b0e60e00e6caf7,0x7b67bbb6b6b00550,0xc4bb1b47b6b7b556,0xe464b4bb443bb667,0xe27c0e25b27c0e21,0x2e21e7c6b1b1b6b1,0xf0e2a31df0e24c4c,0x6b1b6b1e21b3e2e6,0xe61b201b6b2061b,0x5502260e021b61b,0xc19f4bcd12550e20,0x4b461e44b1e3443e,0xd3113b4b64b64b33,0x3b4b4bc2f4b1c4bc,0x7c4b4bbbbb44bb3b,0x600441e4b75f7d7c,0x1b22485f1b7b220,0x20660e20e0440e20,0xc2f4b66507b00520,0xb4b40ebb3b3b4b4b,0x5f4fd441e4b7c7c4,0x4b4b64bbb4b64b68,0xb60e4b0e64b664b6,0xb4b44bb46685f4b4,0xb4b4b444b4b3b3b4,0x11cd311cd13e4b4b,0xbc334fd445b43b3b,0x49c52f4333b3b1e4,0xbc3bbcbc333b0ebc,0xbc0d9c52f4330e3b,0xec0ebc1cbc433b0e,0xbec1ebc1c0d0d1c4,0xc442e4bbc1c4bbb4,0x41c3b3b4b4b40e31,0x5b331e4bec1c4b4b,0x52f5b5b333b3b1e4,0x11cd31145c0e5b44,0xc74fe7f44bceccd4,0xec4bc4ec74f1c44b,0xb4ec01f0e44b443b,0x401f44b4b3e44b44,0xb01fbc01f4b44bc4,0xbec38f3e4bf31df4,0xe44b66446444b444,0x40e6464b66466460,0x38f467c4b4b64b4b,0xb01f444b4bc4b1e4,0x4b44bc444b4b3e44,0xf1e4b3bec2e4b47d,0xe4bc51df4b4bd40d,0xfecd40df5b4b7c0,0x1df26f5b5be7fec1,0xe7c0e4b95f35f04,0xdfbc4b731dfd40df,0xdf20fd6f0e4bf31,0x640e60e46b6464de,0x40e6b467c66b465b,0x43b3b1e44b33661e,0xb444b44bc1e44b4b,0x6446462e46b663e4,0x43b411cd4113e6b4,0xb2af2af244f244cd,0xf2f4ff80dfa21df5,0xc7c27c7caaf27bba,0x27c1b1b22bcbc227,0xf7c7c27c1e2441df,0x241bbcbb2427b2aa,0xb2bb2247b7b2242e,0x55bb40e202022bcb,0x7b45f66f21df61e2,0xe6b007b7c6b6b446,0x22f2f6f22f77f7b0,0x1df7c7c7f0df09f2,0x4243e2bc9c27c234,0xc242559c27c42020,0x8e24c4c5e2441df7,0xe27c26b1b1b6b08f,0x1b6b1b6b3e21e7c1,0xdf66bb6bb60d61e2,0xaf22f666b66b6251,0x6b6bbbbb2af7c66c,0x6b6bbb66b6b6bb66,0x70d4b0f17f37bb4b,0xdaf6bb6460d66e4f,0x46467c67c66b66b6,0xb20d2e6b44e4f7c6,0x21b1b20d22bcbb2b,0xb60d646bb7c2242e,0xc67c66b66b6fc66b,0xb6b466b464664bb7,0x344bb116b6bbb66,0x335b345c4b0ffd64,0xcdcd5c5c0d0d1c7c,0x1e6b6600ec5ccd5c,0x1bbbcb0ffd7b87b8,0xe01b00442b2b1177,0x401e4f8ff7f44550,0xb0201e7b1e201b22,0xb44f8f2d4f7f7227,0x1f3b3b11bbd1fab2,0xb1e23e01e413bbbd,0x25e01e43e21e01e7,0x2020e02bb4bb713e,0x77bbd1f0e1005200,0x36b116d446bbbd1f,0xb6d6d0e46d46d6b6,0xe4b412b446d6d4b,0x4b4b64b664b4b66b,0xbc0bc474f48331c4,0x6b6b63e6b0e63306,0xccd33bc1e3bcb0f3,0xd1ccdcd1cbc0d0d1,0xe633ec0ecd1cecc,0xf6b6b62e6b1c1c6b,0x1e64b46604505574,0x64b4b64b64b6644b,0x46b0e67c66b46004,0x34b4bbbbb0e6b446,0x221e43e4b338d7d3,0x4b1e20020e0221e0,0x1e04b4b64b66464b,0x627f40e5b445b65b,0xfbc4b1c4b4b1c403,0xc4b4b41c441e4b39,0x661e4b7b7b4b4b41,0x66866460e44b6644,0xb4b64b4b40e6464b,0x46465b0e680e45b4,0xe680e40e5b65b5b,0x65b5b65b5b46465b,0x6866460e44b66446,0x4b64b4b40e6464b6,0x2e20e0221e0224b,0x2be01e43e264461e,0xe27c5e27b67b61e,0x2af7c7c27c226b6b,0x1e26b5b5b6b3e27c,0xaf22f22f7c27c27c,0x4404354b647b2e22,0xe1b4b01c24b4b41c,0xb1b40e31c551c4b1,0xb4436f1b54f3b3b1,0xf77b0f71b1b551b1,0x67b20800544b6454,0x507d7d6b6b66440e,0xb0e60e6b6607b1e6,0xb00aab770b0b6b6,0xb081c46645f6b60b,0x41b41b4b2e419f67,0x41b1b40e845501f4,0x1b1b5547d1b441b4,0xf444b4bc4b2e438f,0x444b4b40e8444b01,0x27f1e4b47d4b44bc,0x24b01f41e242e244,0xf27d2e20bc20bc44,0xbb54b4b4bb42e201,0x8af004bbb1e24b5,0xb6046d5f43e200e2,0x4b44b4b439f4b401,0x4b424b44b4b1e2bc,0x11dfbcbc01f4b44b,0xf01f7d24b4b20e42,0xb21ebc21e4b27d01,0x7b0f7b0f4b4b24b4,0xd5f4436f1b477ab7,0x41b447c441b44664,0xb47c0e1b4436f41b,0x1b7c0e1b7ceaf0e1,0x662e1b7b0e1b7b1b,0x20e0221e02266060,0x220061e06446042e,0xb61b62e2001b62e0,0x1e41e21e04064461,0xe01b61b61e21b2e0,0xb0df4c2f1e22e021,0xfc2f3441b54f0445,0x1b5b0dfc2f445b0d,0xf1b54fc2f370df1b,0x1b7c433c2f31e436,0x7c441b0e4c2f2e,0xdf0e1b44334341b,0x41b1b0e4d1f1e4ad,0xb10f3b4551b51b7c,0x1b7c0bf81b1b09b7,0xd42e1b7b1b1b001b,0xe202027b7c220d40,0x20022065561e27b1,0x1e27b7c226b7b02e,0x222af5b2af5b7b20,0xf5e2f4ff6fe6f27c,0x3e26b1b1b6b1e208,0x449c461e07b26b6b,0x7b61e2be01e43e26,0x40d461e0403e27b6,0xb61e2be01e43e264,0xb07f6607f3e27b67,0x5b7c5b666b1e67b7,0x7b0e7c6b7c6b6b7b,0x27b6b26b2e7b27b2,0x4664467b7b1b221b,0x2567b51e27e02264,0x4461e0227b67b61e,0x7b61e2be01e43e26,0x1b4c2f1e483e27b6,0x1b4436f1b410f44,0x222e1b10f4004040,0x204e20d40d47b22f,0x227b0e256566b7b0,0xbe01e43e264461e0,0xc27c5e27b67b61e2,0x27c22f7b5b22f5b7,0xe2661b6b1b7b005e,0x1e2020207b27b7b3,0xf80df22fa31df27c,0xe6b7e22af5b22f5b,0x27b7b27b21b6b1b0,0xb7c6b5b0d5b6b6b2,0xb665650e657b53e7,0xb2222f22f52257b6,0x61e07b7c7b07f5e7,0x61e2be01e43e2644,0x661c1c663e27b67b,0x666b60e36bb66b6b,0x6b6b60e6b0e67c3b,0x66b66336b6b1c6eb,0x66b6b60e6b67c3b6,0xb66b6b61c661c1c6,0xf67c3b666b60e364,0xb776b6b60e6b6618,0xdf6b6ab0bab0babb,0xab0babd5f7766251,0x6b1c61c0e618f6b6,0xe6b67c66b66336b,0x10fc2f7cc2f6b6b6,0xe67c18f67ca0fa0f,0xa0fa0f1e7c337c30,0x1f666bd1fad0df7c,0x660d6b67c0e66b6d,0xf6b6ab0bab0b6b6b,0xd6b0e66b66d0e6ca,0xf4b6a5f344b44660,0x34bbb11bb11bb1b0,0xf0e31c3e4b29fcd,0xf28f4b4b3b3b0eb,0xb0f1c1eb0ff51dfb,0xfbbb0f1cecb0f1c,0xfd5f4428f0e7ecb,0x415b411daf7bb77b,0xb60e36464b66d6d4,0xb6b0e644b1c3b666,0xb65c6b6b60e6b666,0xeafd1f3b3]) KE O9 Pb rfl (by decide+kernel)
def MS:=[[H,A,K,J,D,G,AM],[H,A,K,J,D,G,AK],H::A::K::FD,H::A::K::Ji,[H,A,K,C,I,D,A1],[H,A,K,C,I,D,AK],H::A::K::IQ,H::A::K::Hc,H::A::K::IP,H::A::K::Hx,H::A::K::Hz,H::A::K::Ht,H::Ex::Fp,H::K::C::Hc,H::K::FD,H::K::IQ,H::K::Hc,H::K::Ai::FT,Bb::A::Ay::I3,Aq::A::AU::HA,Aq::AU::Hl,[A,K,C,BO,I,F],A::K::FD,A::K::JF,[A,Ap,J,C,I,AM],[A,AF,C,Cs,0xffaafaaaffaabaaa,F],[A,C,EG,I,F],[A,C,Aj,Ct,F,AC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P2:LevelN true KA 6 MS:=levelStep_fast (nl:=46) (nx:=Pd) (decHints KN 264 [0x85fcd438f1719f17,0x6d6d4419f4cd4466,0xe727f1738f474f44,0xe485f6bd5f44a5f0,0xd5f47c7cf8f4f7f0,0xefc4fcfc7c4fc466,0x6417f7c0e6464610,0x9fbc166fc6b66b44,0x5f7c666bcd0e6462,0xeaf66b85f66b6b6d,0x2b4bc7b0f111e6b6,0x1e74bbc39f4bbc2b,0xfb0fabab7b0fabab,0xfabb0fb0ff51dfb0,0xbf3b1c7c3b474bea,0x6b3344fdfd0bf4b0,0x4c2f3e6b4336b31e,0xfc0e47cfc40e6464,0xefc47c7c43343fc,0x67c0e64646464faf,0xe45b45b4e4660d6b,0xc26b3e5b0e45c5b0,0x26b6b26b6b7c6b27,0x8d1b221b5b6b0d5b,0xc4c0df6b6b7c6b6b,0x1e3b1e21e302fe27,0xb1b0e6bbe21e43e2,0xd5b7c8d3e2421b6,0x220d5b]) KE O9 Pb rfl (by decide+kernel)
def MA:L LN:=(MR++MS)
theorem LY:LevelN true KA 6 MA:=(LevelN_append P1 P2)
def L0:=toC16 MA
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem LZ:284=MA.length:=by decide+kernel
def MT:=[BQ::HB,BQ::JQ,BQ::Al::E::BJ::EY,BQ::E4,AI::Im,AI::Hy,A5::N::Hm,A5::M::Im,A5::I4,A5::U::Fm,A5::U::E2,A5::Hm,A5::Im,A5::E4,0x3f003f00::P::Fa,AT::JR,AT::GC,AT::FE,Ac::O::P::E6,[Ac,O,E,H,A,C,D,Z],Ac::In,Ac::N::Fx,Ac::N::JS,Ac::G2,Ac::JT,Ac::P::EZ,Ac::P::FB,Ac::HC,Ac::I4,Ac::U::E2,Ac::Hm,Ac::Im,Ac::Ae::F5,Ac::GC,Ac::HK,Ac::JU,[Ac,E,H,A,Bj,D,G,F],Ac::JV,Ac::Go,[Ac,E,A,C,Bj,D,G,F],[Ac,E,A,C,Aa,D,G,R],Ac::HT,[Ac,E,A,C,D,EU,F],Ac::AW::Gb,Ac::GL,C1::E::Bp::Fk,Cc::FE,Cc::E::An::Fk,Q::JW,Q::O::At::Gh,[Q,O,E,H,A,C,D,Z],[Q,O,E,H,A,C,D,R],Q::O::Io,Q::N::Bd::E0,Q::N::JX,[Q,N,E,H,J,D,G,F],Q::N::GM,[Q,N,E,H,C,D,G,R],[Q,N,E,H,C,D,G,Ah],Q::N::Go,Q::Ig,[Q,N,E,A,J,D,G,AH],[Q,N,E,A,J,D,G,Z],Q::N::E::Jh,[Q,N,E,A,C,CU,D,G],[Q,N,E,A,C,I,D,AH],Q::N::E::Gt,Q::N::JS,Q::N::E::Hd,Q::JQ,Q::Al::G6,Q::Am::P::GB,Q::JT,[Q,Am,E,H,A,D,G,R],Q::Am::Gr,Q::AO::JX,[Q,AO,E,A,Ao,C,D,G],Q::P::Ae::EX,Q::P::IR,Q::P::Ip,Q::P::HE,Q::P::H::FB,Q::P::FB,Q::U::Fm,Q::Im,Q::JR,Q::JY,Q::Ck::JC,Q::At::H::E0,Q::At::A::Ao::FC,Q::At::FR,Q::JZ,Q::GC,Q::HK,[Q,E,H,A,J,D,G,R],Q::JU,[Q,E,H,A,C,I,D,R],Q::E::H::J0,[Q,E,H,A,C,D,G,Ca],Q::E::H::Hd,[Q,E,H,C,Aa,D,G,R],Q::E::Bp::Fk,Q::FE,[Q,E,A,J,C,I,Z],Q::H4,Q::F1,Q::HF,[Q,H,A,K,C,D,G,R],[Q,H,A,K,C,D,G,Ah],W::Ig,W::Al::Gz,W::Al::G6,W::Al::Gd,W::P::FB,W::C6::EX,W::M::E::Gt,W::M::Hy,W::AP::G6,W::S::Az::E5,W::S::HS,[W,S,E,A,C,I,Z],W::S::Af::E5,W::I4,W::Hm,W::Az::Fc,W::GC,W::HK,W::JU,W::JV,W::J1,W::FE,W::E::An::Fk,[W,E,A,J,C,I,Z],W::E::Ih,W::HR,[W,E,A,C,D,AG,AC],W::Af::Fc,W::Af::J2,Bk::JX,Bk::Iq,Bk::Go,O::Ad::Io,O::Ad::H::I3,O::Ad::X::E6,O::Ad::X::GG,O::BU::Aq::E6,O::P::A0::E6,[O,P,H,A,Bv,C,D],O::P::Io,JW,O::P::H::II,[O,P,H,A,C,D,AK],O::P::FV,O::P::II,O::M::E::Ak::GG,O::M::Af::E6,[O,M,H,A,K,D,F],O::M::FV,O::U::J3,[O,U,E,A,D,F],O::Ck::FF,O::At::HD,O::At::Jj,O::Cl::E6,O::Be::J3,O::Bl::FV,O::Ag::Io,O::Ag::H::I3,O::Az::HD,O::Az::IS,O::B0::HD,O::AJ::HD,O::AJ::Jj,O::E::H::IS,O::E::H::Ak::GG,[O,E,H,A,C,D,A1],[O,E,H,A,C,D,AK],O::E::H::AX::GG,[O,E,Ak,A,C,D,Z],[O,E,A,AF,C,D,Z],O::AW::HD,O::Af::HD,O::Af::IS,O::Af::A::AX::GG,O::H::X::FV,O::H::X::I3,O::Io,[O,H,A,K,C,D,F,R],[O,H,A,K,C,D,F,Ah],[O,H,A,K,Aa,D,F],O::Aq::A::AU::GG,[O,A,Ap,C,D,AM],CA::M::FL,DK::HR,Ce::M::E::Ik,C3::M::Hy,[0xffcfff00000000,M,E,A,C,Aj],DM::JQ,DN::I5,0x8cc08cc08cc08cc::P::J4,AA::CD::EX,AA::GC,AA::F1,AA::HF,AA::A::AL::Ge,AA::A::AL::E8,AA::A::Ap::HA,DO::Fy,N::M::Bd::E7,[N,M,E,H,Ay,D,F],N::M::E::H::H2,N::M::E::H::Fs,[N,M,E,A,Aj,F],N::M::E::Ao::Fh,N::M::E::JF,N::M::Af::E7,N::M::Gr,N::M::H::GI,N::M::Fg,N::U::I6,N::U::J5,N::U::E::A::GJ,N::Ax::E::Gl,N::Bd::Fe,N::Bd::EZ,N::At::EZ,N::GC,N::G5,N::E::H::J6,N::E::H::He,N::E::H::Gs,N::E::H::F8,N::J1,N::E::J7,[N,E,A,J,I,F,AH],[N,E,A,J,I,F,Z],N::E::A::J6,N::E::Hf,[N,E,A,C,CU,I,D,F],N::E::Ih,N::E::J8,N::HR,[N,E,A,EJ,I,F],N::E::A::Hx,N::E::A::Hz,N::E::A::Ht,N::Af::Fe,N::J9,N::F1,N::HF,N::H::HU,N::H::JP,N::A::HU,N::Fw,0xc0c0c0c0ccc0ccc::E::A::Du::EY,B7::I7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P3:LevelN true KA 7 MT:=levelStep_fast (nl:=284) (nx:=L0) (decHints KN 5119 [0xb1b0b1b7b9011001,0x5fdb0101101e2020,0x1100eb7012b0283,0xe0a01b200553e00b,0x5e1df41e0a12df43,0x20e04cfd02df2e0,0xe264461e07b0020e,0x7b67b61e2be01e43,0x110a75f1010013e2,0x2ba31dfd6f62f010,0x1001a2bacaabe7fa,0x11ebeb10ea90110,0xa731df2552200210,0xb1aa7b7baa731dfa,0x55220020b11012b2,0xe6fa2b85fa2b85f2,0x7f5b662bdb10a62f,0x4ec4361b64ec626c,0x43b6443bec4644bc,0x4b0e244ecec42400,0xb4ec4b2e4ec1c424,0x4b40e3444b7b1e44,0x46442e4b44bc444b,0xb4640043b6441b1b,0x1c4245b2ec6441b1,0xb5b44337b1e45b44,0xc65b66b62e5b0e45,0x66b50f4e6c4f63be,0x5c47bc4f9b50f50f,0x201eb50f850f50f,0x6b6207b4bb9b95f2,0xb204fd02201aa95f,0x7d63bec62b2b12b7,0xb0e640e65b66b0e6,0x620f20f6b6b20f65,0xb6b6b66b0e66b6b,0xbab0b0b2b0b0c0c,0xa1df7b8668c0c12b,0x27b87b84480e388c,0xb6b7b6b1e688286b,0xb1dfa7b86b7b7b86,0xa26fab041df2ba1e,0xbf31df10ea2b1eba,0x2a2b11abebfb1dfe,0x7baaba26f2552200,0xb0beb2b0b1a0b7b,0xb255220020b0b11,0x1df1c669b1e60e2b,0x6b266fbf65b4661d,0x8d0e6b0e6868d626,0x666b6b60e6b2d0df,0x63e1df466b12df1c,0x2606c6621cf0af0e,0xf01f66d0f6266b0e,0xf683faaf6b6b6601,0x7b7b1e66b6686695,0x2b6b6b0e60e6b0e6,0xb7d9baaff0f8f0f1,0xf88d820f20f5c47,0xf12baabc12dfaaf2,0x26f12f1df2ba2f1d,0x33627d65b460e366,0xb6686266b2662260,0xb6b95f667b5c86b6,0x6b88666b0e66b666,0xf99112df1a2b2bac,0xb0b0dab0b71112d,0x55220020b0ba0b77,0x6b6a0ba0baaba0b2,0xb0b0dab0b0b66baf,0x60b60e0ba0babab0,0xba0bafba0b6b550b,0x66341df6b6a0bfb0,0xbf31dfc12df2b2b1,0x2ba041dff32df0e2,0x7cf1c66222b2bdb1,0x1df000e62e1df466,0xb61b6261b27b66af,0xe683d0df441df0e1,0x60e1b60e1b1e61b0,0x41df1b97aa1b1b0e,0xfe4f3b69c64b9c64,0xe01e80801e81e210,0x42e0201e21e01e21,0x7b43b07b9b8de01e,0x69be4f5c00e610f8,0x3b93b5c46bb6bb3b,0xb2b2b3bab0e2b3b9,0xf2b8d880e2b0c2b3,0x7f2bab1e2bfb2b22,0xdff8f4c0df2b2bf,0xac1e7aa0aa9a94c,0x222e0ac771e24e,0x1b6655674f02a10b,0xb5ac01910b0b74f0,0xb807b5595f27b569,0xbb7b4595f7b574f9,0xf005e27b27b227b4,0xf1e27bf4f2200274,0xa4e2007b22007b44,0x6b7b544f1f4ff7f1,0x50027b8d027b7b55,0x9bf4ff8f9b8d800e,0x4f10f88d843b07b8,0x21e07b99b001a9a4,0xa162273b000b1b1b,0x2e93b61161662b1,0x1e0771e27e01e799,0x54f65b5b6610e022,0x2bf6f3b0b35f2b0b,0xb64b4b645f770bab,0xf36f54f43b6b664,0xbab2bdb10e0b45f1,0xbab0babab0b2b2ba,0x2b778cabab12b770,0xb0b110b0be4f36f,0x11a0baa1a09f2bac,0x20020ba11a0b12ba,0xb7b0ea2baa002552,0x7f0061b61b1b6267,0x6cd3b6617b8d54f0,0x9a907ac00c07f66b,0xe7073b0c2e7aa0aa,0xe0ac001e24e0ac0,0x29e03e73e9090022,0xe80801e80022001e,0xe21e41e022e03e21,0x2e0201e2be022e03,0xf3b655627b655602,0xc7b474f7b9b808a3,0x7b27b227b657b641,0xe201f45f18f005e2,0x827b274f7b08f2,0x2027b207b251df22,0x8f777b14e2007b2,0x7b9b8251dfa810b,0x608f10f88d87b43b,0x1df9b8d836f5c00e,0xb9000c2bdb1e125,0xb0b9a928f6fdb10b,0x9f10ba928b1f3b00,0x1c7b4222b73b1a90,0xb9b69b1b9b1b9b64,0x27b67b0e1b7b67b7,0xb7c7c00f00200f7b,0xf7b0000f00f1e07,0xe87b0e00f7b007b0,0x84d902df0e89b840,0xd3b8d3b7b3b28208,0x4d4d44f08f4489b4,0xd4d8d82d4d0e8008,0xbcd0bdb3b0b4d84,0xb3b0bab0b3b3bdb4,0x6d1f64b3b618fab3,0x18f3b5c07f3b46b6,0xb0cac713bab10e0b,0xb44b4b1bf4b7d457,0x1b2201b27d0095f4,0x9b551b1b560e521b,0x1b551b7b4b4b1e1b,0x2b313b4fd492b91e,0x2b2e0b0c2b0b42b9,0x10b2b2b12b110e0b,0xb1710b12b17662b1,0xe0b2b2b0b0e70b0,0x2b0b2b0b2b0b60b6,0xd89b662b0e0b2bab,0x4b10f888d4b38f57,0x6baf6612f660065,0x664466b91dfbb660,0x6b256791df7b60e0,0xdf56559c6bb65526,0x19f7b661b66b6ee0,0xb6b6b7b9c12f7b66,0xb0e566b7b0e567bb,0x6b81b1b94bbb47b6,0xb83b87c84833b848,0x5c81e6b1e6885b86,0xa1df6b886b886b6b,0x7c841e88d68807c7,0xdaf8d8842e84d9b8,0xd89b4d3b7b3bbbbb,0xb86b84d881b884d4,0xb87a1df87c843b86,0x1e63b3b886b86b83,0x86b6b3b86b3b6b6b,0xa00a1c9fa3b883b8,0xb101ea0acaf1ac2b,0x2a2b00aa1e1d9f12,0x7baa11aa111e5200,0x64b4e67d64633b65,0x67c4b84b4b66865b,0x81e64b0e64b664b6,0x1df4668cf1c664b8,0xaf6001e6022660e,0x6655266b220621cf,0x83f28f6b6b664b4b,0x7b9b1e66b6686655,0xb6b6650e6b6617f6,0x28f2bab2b80e12b6,0x88d84b4b3b57d9b8,0xab0bcaf12b28f10f,0x22a0e0b000b0b98f,0xaab110b0ba0b0bcc,0x1e617f6b60b0ba0b,0x661e1df4669cf1c,0x261b266af1df0066,0x3d0dfdaf0e1b61b6,0x60e1b61b66550e68,0xaf1b1b97a90e1b1e,0x5884b9b87d840e8d,0xb4b3b4b3b4b3b585,0xb4b884b28f8d7c89,0x44b885584b4b8d84,0x447c7c222df7c27f,0xdbd27b001e7b007b,0x7b7b7c7cbd1b1b2b,0xb7b687b1e67b17f6,0x67bbdbd7b7b1b1b7,0x64466322dfad0df6,0x6266b22002667b00,0x2e67b67b67b38f1b,0xab0b7b6b6556b57b,0xe0b0e00e0b422df,0xba0baab005502200,0xb3b0e619f6b6a550,0x63b0e63367d67d65,0x11df63b66864b66b,0x67d6627f3b86b3b7,0x73b881e66b0e66b6,0x727f0b0b2b32b9ab,0xe01e21e01e93e01e,0x1e2de01e21e01e71,0x4338a2bdb10b93e0,0xe2001e21e52e2002,0x522551e052004b81,0xc44beceafbb22552,0x4b4b0ebb0dbb0d49,0xe49c9c0ebb9cbbbb,0xb3b5c5c3b1c331c1,0x2d440dbb1cecbb44,0x44333b3b0e43e34b,0x43b1e344b49c3b3b,0xc0d9c0d40d2d443b,0xe3b34b3bb4b4b0d9,0x3b41e34b44b40e31,0x3444b9c1e3b49c3b,0x1e31e3b1e31e3b1e,0xbbbb4b4b9c5b9c5b,0x4b44b4b9c9c4b4b3,0xb45c5c45b445b44b,0x64b65b6b65c5c4b4,0xc6ec4e6464439f64,0xe2d50f2d5b2d5be,0xf0e49c443bec444b,0x50f50fec44b49c50,0xf9c44b4450f4e4ec,0xcfafbbbb4450f450,0x6b665b6b649c44be,0xf4e6461e436464b,0x5bec665c2e64ec65,0xcfaf444b0e2d5b2d,0xf4e44b50f49c1e45,0x44b4410f50f50f10,0xbbb5b46bbb1e450f,0x6433430e44b0ebb5,0x45c5c0e43346330e,0x44b3e49cbb43b3b4,0xbbecbbec46646446,0xf5becf5b20fc6f44,0xf50f4bb450f50fec,0x4b0e644b49ce4f50,0x4d66b0e65b65b4b6,0xf446866c4f666b66,0xd66b4d66b6007bc4,0xe6bb6bb33666b60,0xbbb3b3b66880e633,0xfc66b66bb66bb66b,0xf64640e64630e66b,0xb440df66b64a5fd1,0x6bb3364666b60d66,0x664bb3b65c66330e,0xe050e04e5bb64664,0x51e429fc51df442,0xe5052e05e51e7b2e,0xe45e01e7b5e01e41,0xe20404f50bb49e01,0xb0e4043bb30e4304,0xe0bb003b883b4e0b,0xe8be00e434304e22,0x201e21e01e288001,0x1e41e01e41e01e20,0x664b551e01e3bde0,0x44646622600660e0,0x664b66b6b610f646,0x5c66330e639fbb64,0x4046bb34364bb3b6,0xc3bb3bb34b4bbbbb,0x1c7b7b1e49c1ebb9,0x4664b6b665b6b6bb,0x84e6461e464645c6,0xe4d5b4d5b2e643b6,0xc85c5c3b43b48fb0,0x8662e86686440e65,0x64664b6b665b6b68,0xc684e6461e464643,0xf51df4404e22e64e,0xb883b4e04b02e43b,0x404e20e07b04b003,0x88001e84e083e03e,0x67b607b8066c4f5c,0xc4f440e66b6b666b,0x7b6680e656080c4f,0x3beaf4404e20e650,0x3b883b4e04b02e4,0xd5b2d5b0e07b04b0,0x5e45cfaf0e44b0e2,0xec4881e44b50f49c,0xe450f44b4410f88,0x50680e06046600e2,0xb4c4f45c48fb4d4d,0xfc4f889b9b0e80e7,0xb447b7b8fb7b7bc4,0x6b63e87b7b9b9b87,0x6bb363666b6b666b,0x66330e6bb6bbbb34,0xb666b6b3e6bb3b68,0xbbb346bb363666b6,0x6866330e6bb6bb6b,0xe4d6b4d6b2e6bb3b,0xc85c5c35c39c8fb0,0x62e83386bbbb0e65,0xb4d6b4d4d04f0e86,0xe639c30e5c8fb4d6,0x44e83386bbbb6881,0xdbb0da5f9c6bb4bb,0xcbb9cbbbb1c1ebb0,0x5c3b1c331cbba5f9,0xbeca5f1ebb9c3b5c,0x6b6b666b6b6bb1cb,0x5c66330e6446bb66,0x6650f2e64bbbb3b6,0x46bbbf51df04f43b,0x9f4c51df0e4bb4bb,0xd4466370df370df2,0xcbbbb5cbbbb0dbb0,0x335cbb3b3bbb4bb9,0x5c1ebb3b5c5c3b5c,0x2c4bb5bbb5b5e45c,0x5c06fe4bb5bbb5b4,0x4240e21e41e3b5e4,0x1e42421e41e240e2,0xc0e27c8e24c4c2e2,0xb6b1b6bbe21b3e27,0xdf661e20bf7c0e21,0x1b264466522dfad0,0x6cf6260e20e060e2,0x24c1e262263e27b6,0x1e20e025253e243e,0x2202204c4c0e2020,0x7c43e26b41b42020,0xe21b6b1b7b1e27b4,0xb60024c268b26004,0xe521b260e022461,0x52555b2bb21b61b6,0x28b0e2661df0e24c,0x1e29c121df2561df,0xb27b2e20e50e20e5,0x1b1b7b1e21e7b227,0x25b0e27c1e27b27b,0x6b1e27c6e24c4c2e,0x417e21b9e26b1b1b,0xb41140e34130b40b,0xe544114334131131,0x44fd3b4db41b1b40,0xe14110e41b1e4fd,0x477446b1e4741144,0x446b6b445b5b46b4,0x44771df3b4334433,0x335b33b3b551e311,0x540500e5ae1df565,0xe1df01f55251b51b,0x43861df383f7b55f,0x1f441b41b4b1e43,0x41b441b1b40e3455,0xc532df11b1b551b4,0xa4f861df71bc373e,0x44ec832df6b64b4b,0x7113131861df4cd3,0xb3b0b6b110b5e37,0x1e4344b4e349f4b3,0x63364b33434b4646,0xb63b3349f3664b3b,0x445b3e30e43b4b34,0x5b2e430e4d42df3b,0x33b5b0e349f635b3,0xb184f0b1133e5b0e,0xb10b44a61dffc340,0x110e2b1ab13b1dfa,0xb0eabbbbbabd1fab,0xe07505bbd1fab2b2,0x45050070b0055050,0x1e056f2050505200,0x2f2205202266001b,0x50501e57b1df0506,0xe023e040e040e05e,0x21e07b0e07b0e020,0x7702b3e25e01e43e,0x4cb1df01b3e01100,0x1b0056f600e20e04,0x9fab1005200220e0,0xd1fab110e2b10b1d,0xbd1f2b0eabbbbbab,0xb1710b11bb11c5fb,0xb0bbb6b0b60b11e,0xab17171e9f716611,0x441177bbbb74711,0xa51e025250575750,0x545453e00e50e0a5,0xb57b52052e025250,0x2200200e250e07,0x44b4b545eb1a2205,0x242422400220024b,0x41e202044bb47b5e,0x13c2f11c13e2007b,0xab2b2b442b3b1bb1,0xbfdbbbb11f7f2bab,0x34bbb34bbbb61df4,0xf8d4b0e35e4b1c4b,0x4bbb4b3b883bad1d,0xd4bd1f4b4bbbbb4b,0xd0e4bf8f7d380dff,0x4b4bbb0e4bb61dff,0x22e01e20e0bb3443,0xbb2022443b883b20,0xb5220200200e24e0,0xee1df525250e0454,0xb4471df2bf4b47b5,0x9d223f2e24b221e4,0x7b95fb5f7b1e21e0,0x7d1e21b202e3f202,0x554b2e52255274f2,0xf4b64e51b551b552,0x221e1b264b4b271d,0x2623f621e4b21e1b,0xe57d646f6261b21b,0xb1b21b1b21b21b23,0xe0b2b0ba2b2b46f1,0xe50b220b0b11a2b0,0x72bb4b046f8660b0,0x759faa220e00b007,0xe3f2050110e01b,0xdf50011eb7b90101,0x7b57b1e51b1b5ee1,0x4b40e4b44b4b1e1b,0xf4f7d1b7bb61df7d,0x2021b1b55095f07d,0xe4b551b21b20e1b,0x7b4b54b51e4b441c,0x4b7b44b40e4bbb4b,0xb0bb07d44f7d447b,0x4b24b4b7d2bb24b4,0x20e0b5f107b444b2,0xc01b1e42520e0205,0x1b7b1b1e2301b004,0x3e0e3f1b0221e47b,0xb1b7b1e20e09d01b,0x5057b88d80e201b7,0xe2025e061e4b5f50,0x6f601e47b1b7b1b2,0xb1e23e02021b4e05,0x1e5005201b7b1b7,0x41b425e05e505005,0xb22e0500fe01e424,0xe3f01e41b1b21b1,0x7b1b7b1b1e2309d0,0x2e02ce01e43e25e0,0x52211a2b2ea2b3e2,0x23e056f01e47b7b5,0x1e25e07b1b7b1b2e,0xb11e26e052de01e4,0xe2b3b16b113c2f10,0x4bfdbbbb11abab40,0xb66bb334b4bbb1bf,0x83ba0f6b4b0e35e4,0x4b6bbbb0e4bbb3b8,0xd0e4b380dffd6d1f,0x144b4bbb0e4b1bff,0x42bf0b59f6dfd7fd,0xf6b664bcdfd446b6,0xe0b110b1eb10b12b,0x6271df4b60b6b113,0x4b4b64bbb4b364b6,0xe4b0e64b664b64b6,0x4b64b66271df0e60,0x16b11341eb10b14b,0xdbbbb114eb77113b,0x34664bbb471df4b6,0x6b4b0e33e4b44bb3,0x464b4b3b4b5c3bfc,0x6d2e4bcdfd4b4b64,0x4b4bbb0e4b471df,0xb001101100e12b0b,0xa2e00]) KE LY LZ rfl (by decide+kernel)
def MU:=[B7::E4,B7::Fm,B7::Fr,B7::GA,B7::E2,Al::Ir,Al::P::J4,Al::P::EX,[Al,M,E,C,D,G,F,Z],Al::Ax::Fm,Al::Gz,Al::E::GH,[Al,E,H,C,D,G,F,Z],Al::Is,Al::E::Bg::EY,Al::HG,Al::I5,Al::G7,Al::I8,Al::E::Aq::EY,Al::HV,Al::E::Ii,Al::Gd,Al::Fy,Al::GH,Al::E3,Cf::E::Gl,Am::P::It,Am::AW::GB,Am::Af::GB,Am::H::X::Fg,Am::Il,Am::Gr,Am::H::JO,AO::Cg::F0,AO::At::EZ,AO::E::Gl,AO::E::Hf,Cg::Fr,Cg::GA,Cg::E2,Cg::F0,Ch::Hy,DQ::I4,DQ::Hm,Ci::Hy,Ad::M::E::Ik,Ad::M::H::GI,Ad::S::Iu,Ad::S::GH,Ad::S::Gn,[Ad,S,A,C,Av,I,F],Ad::BE::Gn,Ad::Ae::Iu,Ad::Ae::GH,Ad::Ae::Fp,Ad::G5,Ad::FE,Ad::As::GH,Ad::As::Fp,Ad::H::Y::Fp,Ad::HF,Ad::H::HU,Ad::H::JP,Ad::CJ::Gn,Ad::X::Ka,Ad::X::EZ,Ad::X::E8,Ad::CK::EX,BU::BD::Gc,BU::CL::Gc,BU::Y::Gc,BU::Aq::EZ,DR::J7,DR::BJ::FW,DT::Fy,0x2a2a2a2a0a2a0a2a::Ek::EX,P::S::H::E5,P::S::E5,P::U::GB,P::U::E7,P::JR,[P,Ae,H,A,Bv,C,D,G],P::Ae::H::E5,P::Ae::Gf,P::JY,P::Ae::E5,P::Ae::Fa,P::A0::EZ,P::B9::J4,P::GC,[P,As,H,A,Bv,C,D,G],P::As::Gf,P::H4,P::As::Fa,P::H::Kb,[P,H,A,Bv,J,D,G],[P,H,A,Bv,C,I,D],P::H::A::Dq::EY,P::F1,P::HF,P::H::Fc,P::Fi,P::Ip,P::H::A::J6,[P,H,A,J,D,G,AK],P::HE,P::H::J8,[P,H,A,C,I,D,AK],P::H::Ia,P::H::FW,P::H::Hg,P::H::Hl,P::Y::Fa,P::A::Dp::EY,P::A::HU,P::Fw,P::Fc,P::Iv,P::A::C::BO::Fh,P::J8,P::A::C::EP::Fs,[P,A,C,D,G,F,DF],P::Ia,C6::Fo,C6::EX,BV::Fy,BV::Fo,BV::E3,BV::EX,CE::IH,M::U::Iw,M::U::Ie,M::U::If,M::U::E::Kc,M::Au::Hy,M::Ag::E::Ik,M::Ag::H::GI,M::E::H::X::Fh,M::E::H::Ak::Fh,M::E::H::FL,[M,E,H,A,Aj,F],M::E::H::A8::Fh,M::FE,[M,E,An,A,I,F],M::E::X::Fu,M::E::X::E8,M::E::Ak::Fu,M::E::Ak::E8,M::E::Ak::Kd,M::E::IJ,M::E::A::Ij,[M,E,A,C,Aj,F,AN],M::JE,M::E::FD,M::E::C::Hz,[M,E,C,Aj,DB,F],M::AW::GB,M::Af::GB,M::Af::Ke,M::J9,M::Af::Gi,M::Af::Fv,M::H::X::Fg,M::G8,M::Il,M::H::Bb::Fg,[M,H,A,Ay,K,D,F],M::H::JN,M::Gr,M::H::JO,M::H::A::K::FT,M::H::A::K::G1,M::H::K::Fb,M::FX,M::A::Ay::I3,M::Fw,M::GN,M::A::K::Kd,M::A::Ij,DU::Fj,AP::Gd,AP::Gr,AP::E3,DV::AS::E::Gy,AS::S::E::Gy,AS::GM,AS::Ie,AS::E::HA,[AS,E,C,D,G,0xffffffff32003200],S::At::E5,S::Be::F5,S::Ag::Iu,S::Ag::GH,S::BZ::F5,S::Az::E5,S::AJ::E5,S::E::H::GW,S::E::H::JK,S::Kf,S::E::X::E5,S::E::X::Gy,S::HS,S::E::Aq::E5,S::E::A::Bf::Gy,S::E::A::AL::Gy,S::E::A::Ao::Gy,[S,E,A,C,I,F,AH],S::E::JK,[S,E,A,C,I,AM],[S,E,A,C,I,A1],S::IH,S::Af::FG,S::Af::E5,S::G8,S::H::GW,S::FX,S::GW,BD::E::Aq::E5,BD::FX,BD::A::AU::EY,DW::HS,DX::E2,Bu::Fy,Bu::FX,0x3434343434343434::Fj,BE::E::X::E5,BE::E::X::Gy,BE::G8,D0::Fo,D0::EX,D2::F5,B8::Fj,U::A0::Fj,U::A0::F0,U::E::Ej::GB,U::E::Ej::E7,U::E::Gr,U::Fq,U::Ix,I4,U::E::H::A::GJ,U::E::It,U::GM,U::E::H::Kc,U::Is,U::E::H::E9,U::GO,U::I6,U::E::Fg,U::Fx,U::E::A::Kc,U::HV,U::J5,Hm,U::E::A::IK]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P4:LevelN true KA 7 MU:=levelStep_fast (nl:=284) (nx:=L0) (decHints KN 6519 [0xb110011007ac1010,0xb001066a0b000b0,0x1e07799223e07700,0xb0e01133100aa22,0x199125523e011001,0xaa220e0a0e00b77,0xb45b4fc0b10b10b0,0x2f0b1140b0e14110,0xb62e0b92f92f0b9,0xb1441660b6b60b5b,0xb1e5b17710b110e0,0xb0b1e42b35f65f2,0x440e122b10e45b44,0x10b110e0b144120b,0xb443b993b1e5b177,0xfc92f240e11e40b0,0x10146e0df1922b11,0x4220265f0e41120e,0x206d6dfc1b014134,0xb20e104116d336d1,0xb1b551b133131131,0xfd92f6dfd3bdbdb3,0x20201b1b21bfd202,0x20e1011204fd019b,0xf20292f571df9911,0x109b1b1b21b231d,0xb11443b4e21df11b,0x5b555b1771811845,0xe41b65f0e42b992b,0x31130b0bfd3310f2,0x993b4b1d1d4b1331,0xfd6b6b0b0bfdfd3b,0x6dfcfd40b10b13fd,0x42df84f0b0e1fc0b,0x2e0b92f0b0b116d1,0xb60b04f0b0b6bfc6,0x136d1140b0b660b6,0x3b4b1d1d4b133131,0x6b0b0b6dfd3bdbdb,0x3fcfc6d04f1d1d6b,0xe52550e02500551e,0x22e322e322e30034,0x3e50202020200200,0x1eb60b0beb1e67e2,0x3b66b6332b62beb1,0xb66160b116616166,0xe63b64b6331160e2,0xf822df2e1a22df10,0xb333e1bb1c11922d,0xb1c2b2b113b3b4b4,0xb6332e160b11761b,0x1e7003b0e6113b64,0x551e0771e91e25e0,0xe01e23e034430099,0x3e02022441e82022,0x3e522028800200e2,0x24e52550e02500,0x20020024b884ae2,0x20e07e23e5020202,0x799223e0770e0120,0x331001e91e25e01e,0x523e01010e010011,0x3e092e01e7199125,0xe25e01e7001e91e2,0xfe01e71e25e01e91,0x2dfbb2e04001e204,0x7b0e020e020e080,0x6440d461e0407b0e,0x67b61e2be01e43e2,0x2e1eb0e1eb13e27b,0xb1aebaba25522002,0x44eb1173b3b11e,0xe020e02cf9c2e04,0x7b1e0312df7b1e02,0x3e26449c461e012f,0x27b67b61e2be01e4,0xe050e043e051e03e,0xbf0df9c3e049e023,0xb443e20e49c445e0,0x173e21e7b1e20e47,0xfbb7474e193f1eb1,0xabab2b2b1177e11d,0x201b6a1df040e044,0x252f1e05b0df3e0,0x47b22452f34348f3,0x13148f71fd63e200,0xf117333b3b1e71e3,0x3b73b74b70d73772,0xb41e33b0e33bf2d3,0xf4333b3b1e45b346,0x452f45b6bf343352,0x3b3b345b4333bf34,0x1e31315b5b3b35b3,0xf117330e3bbc3bbc,0xe3b4b0d0d4b3bc72,0xbfbc33bc220e3bc1,0xbfc1df2bc23b0e34,0xf1c2252f22e02e21,0x22bc52f1cbc5bf58,0xc1733e200bc3e0df,0xbceb1eb158fbc1cb,0x171331ecbcbc1c1c,0xb4b0d0d4b1cbc1c1,0xc1cbc1c1c3bdbdb3,0x4b22ec0e1c5bfbc1,0x2202202203f1df22,0x469f4b4220220220,0x4b401f4b49e24b4b,0xb1e20e07b0df224b,0xb040de27b01f01f7,0x2020601b0e0601,0x3d0df7b00bf1df7b,0x22452f04004b90df,0xe052f222e052f47b,0xbc1c443142df2e22,0xb1cbc1e4ecbc1c1e,0xc3bdbdb3b4b0d0d4,0x32dfbb4bc31310e1,0x8f1c44b6d344bec9,0x1c2e1bc1c1eb16d4,0x3b4b4bbc331c70e3,0xcbbbb11ec1c41c3b,0x4bbb4b4b1c69f4b1,0xc1c1e4b1e43e4b1c,0x5c3b5bf1c58f0e31,0xbec1c4b4b44b3b5c,0x4bbb0e4b69f1c0e4,0xc330e3bbc3b2e34b,0xb4b0d0d4b3bc411b,0xe43e322bc0e31e3,0x411bcbc313133b3b,0xe343b43b40d44b37,0x4b44333b3b1e44b4,0xb44b44b3b3b6d34b,0x43b3bf342e344b44,0xe33b4b34b34b43b,0x4b4b44b4b44b44b4,0xb1e3b44b3b3b41e3,0xb4bf2e31e4b444b4,0xe3b1e34b31e4b1e3,0x30e3b4b3b3b34b31,0x31133b3b1e75b76e,0x75b33772f3b3b0e1,0x5b45c5b0e36bf5b3,0xf5c45c5c7bfae0df,0xb5b44115b35bae0d,0x5b44b4b45e4b35c4,0xe4ae0df5b5b4b4b,0xe4b45c5c45b5b7bf,0xb9c0e4b5c5c7c7c1,0xdb43f43f3dbdb4b4,0xdf0e443f5b4114db,0x75b11f11f5b5bf01,0xdfae0dfdbdb75b5b,0xdb75b2b5b2b3bae0,0x779ffc3410b1130e,0xb60b7717711e730b,0xb3b0b5b0b6b0b60,0x63b0b0b6b60b773b,0x9f6b1e46b4436b46,0xe46b46b6446466a,0xf6b7c6b5b6b6b5b,0x5bbe42e6b446b441,0x45bce45b4460fee4,0xb10f6b7c6b1e5b2e,0xd445e1e9fc5f13e5,0x4b2d2d4b1e4111d1,0x408fe1442babab2b,0xabab2b4b2d2d4b1e,0x2b4bab2b7e49e72b,0x42d0dfec1df21b1c,0x74bcecbcbc637f64,0x1df637f8bfbc45b1,0x8bf9bf6b6bbcbc5d,0x2f66b0e646646466,0x6581df65b66b0e65,0x6b60e6b0e643e0df,0xc45b174bc7d1df6b,0x1df6b61c31619bfb,0xc65bbc171461ec7d,0x45b61e45b66437fb,0x5b5b45b5b45b5b46,0xf0e64660e460e5b4,0x65b65b60e5b65b60,0xdf40e5b45b652f46,0x5b65b5b6454f43e0,0x663e5b52f652f65b,0x6465b581df65b65b,0xb0e6460e44bcd1df,0xec65b0e640e65b64,0x114b4b64b6646ec6,0x77411440e10e4eb4,0x6b6b446b0c5b5b44,0x420405541c46644,0xdf01f44244b2241c,0xf47f4683f7b440f1,0xc644b0e44b446499,0x1f401f44b44b464b,0x44bc444b4b3e44b0,0x4492f4bcecec2e4b,0xf4bc622df032df5b,0xec622df1c35b4492,0x10b3bec5cbc4492f,0x14b1d2b0b15b410b,0xe1ecf0f141e13bec,0x45b5bbc0e4747470,0xbc4bcf0f7bc47f0f,0xdf4b42d2d11bcf0f,0xe44b443bec0e4681,0xfec44b44b44b20f0,0xb4b4b5b44ec20f20,0x4420f45b48bf2e45,0x20f20f4b444b444b,0xb20f44b4bb81df4b,0xc344b44681df40e4,0x40b10bec032df1cb,0x71ec632df0e1bc5b,0xbcf4b4b47f11bc47,0xb47f44b37f444bec,0x4b644b0e64b4b364,0x640e660f0e64b61e,0x410f668f65b64b0e,0x64b64b6466c81df6,0x64b64b664b664b4b,0xacf99f47f0e4b64b,0xf403fbc644b444b4,0x44b03f403f4b4603,0x81df01f4a81df01f,0x46460e60f660e4b6,0x89f64b03f603f6b6,0x4b460e03f44601f6,0x6445f401f40e03f4,0xf603f64b2d613f6b,0xf01f4b03f03f4b01,0x70b72e10b110b103,0xb0b75b0e0b60b70b,0x66abf4b60b6b1170,0x632df189f0bc7fab,0x4711f0f11bc0e141,0xbc475b5bbc0e4747,0x1df4b42d2d1142b7,0x460e44b44360e4a8,0xb0e640e65b64b0e6,0x64b40e64ec620f65,0x4b64b66abf0e64b4,0xec66581dfc7f5c4b,0x4b4b1e45cbcf489f,0x4b4b5b0e44b20f44,0xf10f5b49bf2e45b,0x44b444b4410f20f2,0x44a81df40e4b47d4,0xb5bc7fdb4b4b44b,0xb5b10f3b2b0b2b0e,0xeb70b0bab0bab0e0,0x5b5b440e7eb77113,0x1770b7446b6b4411,0x175b0b60b70b1e71,0x6b60bab0b6b60b71,0x30b74145b66c81df,0xb10b612e71711e7,0xb2b0bab0b5b0b6b,0x140e166ab0b0b6b6,0x3b3b0e16b113130b,0x5b5b66447bc472e1,0x31e499f4b4bbbb11,0x4b44b46330e64334,0x3b3b445c5c0e4334,0x444b444b3e44b4b4,0x46645b4b4b5b6446,0x99f40e4b1cec1cec,0x35b61e44b4b44b44,0x5b45b645b5b665b4,0xb5b45b5b45b5b45b,0xb4b460f6465b4465,0x4a3f410f45b45b64,0x5b65b5b65b5b6446,0x4b65b5b65b5b65b6,0x7ab0b2b5c3e5b4b6,0x14e717168f0b0bec,0x4471711e76b0e717,0xb6b6b5b10b616b6b,0x4a9f6b42b6bab2b5,0x41c40e20fc6f6b0e,0x44b36f20f7c7c20f,0x6c7f68fc6fc6f44b,0xc6f50fc6f4b64b0e,0x65bc6f5bc6f5b20f,0xb1610e5bc7f1e65b,0xe610b10b667672b5,0xb65b5b660e5b60b3,0xff6f43f5b15b15b5,0xb10b10e0b735f743,0x70b0b3e5b65b62e5,0xb60b0e70b3e730b,0xb0bab0b6b0b6b0b6,0x7660b6b60b70b772,0xb2b0b60b60b14fe,0x6446442b0b2b0b2b,0xb132b6b1d2b6464,0xb4091dffc44184f,0xe0b40b440b114114,0xb6b0bfc60b0b461,0xb4ec0b291df0b6b,0x4114144660b6b61e,0x41d413310b110e0b,0x191df1c43b4db44b,0xd6b46640b440b1e4,0x3e41cec1cec6b1d1,0x440b6e46640b440b,0xb60b60b6e46640b,0x4ec0b10f0b6b0b6b,0xd6b1d6b646464464,0xdf1dfcf1df8e01,0x264461e044e0c0f2,0xe022e01b1e01e41e,0x2e11e21b61b61e22,0x707050e010b1e100,0x4e077a0a2e050550,0xcb1df2005040405,0xe8f0e01b001b20,0x2200e21e0447b07b,0x2b9b1df15f220505,0xd660609c66060eb1,0xf56559c4660d4660,0x7c67c65b66b6af0d,0x6b2569c460e06655,0x6b0e56447b69c626,0xe46b6b566b40e564,0x9f0df9c1e404400,0x4545440e04040202,0xf425e4244991df42,0xcbb27b2e4244591d,0x1df7c27b9cbb7b29,0xbb7470e177c7b249,0x193f1193f77b11df,0xf171e5472e144aa1,0xb11ab0e193f1e193,0xb60b2b0e0b542b2,0xa2b111e0bc11df6b,0x5004040660b0b11,0xa1df6467b07b0202,0x5052265560464642,0x20551e07b67b61e2,0xe040e02256565252,0xe020e023e0550040,0x4f91df467b0e07b0,0x501e43e21e04064,0x2e021e07b67b61e2,0x100bb20e02e103e2,0xe00e1a11eb1e1eb,0xdf20060e063e0404,0x47b07b08b200cf1,0xe0550061e0226446,0x221b61b62e201b62,0xe0df1df26e08b3e0,0x1e43e21e04064465,0xe01b61b61e21b2e0,0x572e51e73e22e021,0x1df0ab7ab74747,0x5ab440e57ab75770,0x2df1b4454554334,0x433431b441b1b441,0x1b5440a4f03b45c4,0x1b41b1b0e54a4f44,0xbab0b1b1b0e57c55,0xb60b0b6b0b321df0,0x7d0e600aab770ba0,0x7b7d6b6b44683e6,0xb6b66b666b66b6b0,0xe1df0b0b421df0b7,0x600aab770ba6b0bd,0x3cf1c3466791df6b,0x7d44b10f0309b85b,0xe25b41e20d41e20,0xd0d20201e24cbb,0xf247c27c25b5b202,0x4226b41b42e2591d,0x1b0e2bb4bb40e242,0x602020691dfbb0e2,0x27b7cbb7b2242565,0xb5e24c4c0e25b27c,0x2012f7b1e2412df7,0xdf2020212df22f20,0x27c0e27c402df502,0xbb4bb47b7c7c7b7c,0xb0204e27b221b0e2,0x7b2e256561b6b1b7,0xe26e1df2e27b27b,0x12df8e24c4c2e25b,0x2491df2602df0e25,0x27c2e26b1b1b6b1e,0x1df7c891df7c20bf,0x9e2bbf1e21b3e239,0xc3e07b221b6b1b6b,0xe43e21e06446de04,0x1e01b61b61e23e01,0xe0b2b0e0b3e22e02,0x4c3e06611a2b11a0,0x1e41e055e024e04c,0xe01e21e41e0403e2,0xe20201b7b1b7b053,0xb0b1e01e2bbf7b0,0x1df6b0b60beb0b3,0xeb0bab93f170b0b1,0x60b2e18c0b66ab0b,0xf771e0b111df6b0b,0xbb0b662b0b11ab93,0xd6b0b4b0b001df0b,0xbfb0b0b60b60e0b0,0x1df821dfab0b0bf,0xb0b660bab0b0bab0,0xf6b1e64b6a4f336a,0x3a0f66fb4b66322d,0x4f3b3b66880e6336,0xb6d1f0e60e6ba4fa,0x6b66b7c0e66b66b6,0xb2b0b42f0b2b0b6b,0x2df6b0b0b60b60e0,0x3b2b0bfbfb0b0b42,0xb0b0bab0b0bab42f,0xbab0bbb0b0d0b66a,0xb60b60bf12df0b0,0xb422dfab0b0bfb6b,0xb0babbb2afab0b0,0xb91df6b6ab0b0bab,0x6fbb2e12e0df1166,0xbe91dfb0fb0f6e10,0xab2e1cbfbb2e0dfb,0xf1a5fb9fabab11ab,0xf0b71193f11f22d,0xe70b6721f6b0e7e,0xb64631e67cbfab0b,0x640e6fc1e6042df6,0xb466b44b9f7c0e64,0x6b7672e16b6b60e6,0x193fab0b1e17721f,0xabbb1ab011dfdb66,0xf22df7bb0e70d0b7,0x70bab7ab76b76767,0xf6b67e91dfab0b0e,0xb1177171166f91d,0x2fbb11661eb2b0b1,0x4b70d6b0e711ab18,0xab767670b7742df7,0x7660b1e70a1dfab7,0x1e6a4f33646ab0b7,0x66e0f4b66c42df6b,0xa4f3b65c663363fc,0x6b6b46466b464664,0x80df6b6b66b7c0e6,0xe7171717acdb82ff,0x676721f0b7bb70d0,0xe7bbab7ab7e0f6b7,0xa1df6b6ab0b770b1,0x20d8e24c4c2e2662,0xf0e2052df0e25b0e,0x21a1df4e21b3e22a,0x6b1b6b1b6b1b6b9e,0x31dfbb7c3e24221b,0x13a1df55221e1bb4,0x13a4f330b57baa0e,0xd6b0b0b6110e0b31,0xb3b990bfb4b0b0b0,0xb66d1f0b60bd1f0,0xb0b670b710b0b711,0xe0b40b40e0b21f6,0x136644a1dfd1f0b6,0x61170b0bcd110b31,0xf4b0b0b0d6b0b0b,0xb40b4cd3b0bdb0be,0x1bbe066cd0b60b40,0x25e34e0201fe0500,0xfe03e21e1b1e22e3,0x4e05001b00fe0200,0xe21e1b1e22e325e3,0xc340e02005050403,0x1e200225430e431,0x5253b7b7b3b2022e,0x2fe0220557b0020,0x1e51e71e01e51e2,0x32e01e51e01e23e,0x202505502002003,0x2e326e321e320202,0x2e521e51e23e50e0,0xe21e01e702fe03e2,0x7e01ea1e21e01e71,0xbd1df8e03001e2,0x25e04e323e3ae02,0x603e23b883b1e24e,0xd1df6440e6363030,0xb2443003033045bd,0xe45b449b889b25b5,0xf0e45b5b10f6b5b1,0x49c52f04405b0d,0xf34bc441b43431b3,0xbc007b44bc345a1d,0x52f42e35a1df373e,0x2f2400433033049c,0xb40e39b889b252f5,0xe81e43b52f52f446,0x1e45b441e1df2e40,0x7e48481e45b8e488,0xb883b1e5b488445b,0xdf9e05b5b85b85b3,0x43e21e48e02004e1,0x83b1e22e025e0488,0xa1df30e4fd3e23b8,0xc5c7b5cf01b448f5,0x36a1df70619b87b7,0x2e3400e30551b43e,0x204400e344333bf4,0x1b41b9b889b21b1b,0xb1b43b43b41b41b4,0xb41b1b41b1b44e31,0xf1e31b41b41b5451,0x1b1e33b331b6e33b,0xbe1b1e3b3e1b441b,0x47bd3faf1df7b2e8,0x9b887b7c7cd3f343,0x8802d3fd3f29b00,0x7bd3f88d3f7b7b6b,0x9a1df34551b1b2e8,0x881b1b7b7c347c43,0x88021b1b209b9b0,0x267e01b1b881e1b,0x22446b430e46b34,0x229b889b1e20024e,0xe3030267e0227b7b,0x20024e023340e342,0x223b3b229b889b1e,0xe0224434340267e0,0x8229b889b1e20024,0x801b8551b1b88228,0x383834847b80e1b0,0xb1b80807b87b1b1b,0xb1e81b2821b80809,0x7b0807b87b4dd0f7,0xb87b4d7b38344d5c,0x27b89b08087b0801,0xb2e40e81e4884d28,0x45bae48844545441,0x88445b5e47c4882e,0x5b85b1b881b1e5b4,0x200bf1df9e05b5b8,0x5e048843e21e48e0,0x3e27b887b1e22e02,0x2e0df1dfcf1dfbe0,0xe41e21e41e042e02,0x1e22e022e01b3e01,0x1df861e21b7b1b7b,0xcf0e6ba0f6b6e37a,0x3b6b0d6ba0f6b6b9,0xc6b2e3a0f9e33b88,0xea0f7c6b6b380df7,0x83b1e6b3b883b6b0,0xfd3b3b8a0f83b3b8,0xa42df6b6bdbf7b0f,0xe4cd0e6b64fc6466,0xdbf3b6b5c3b1e6b2,0x75c5e6b46b6b448f,0x6b46bfc44e39a1df,0x3b46b0d4fc6b461f,0xc46b4cd46b3e33b4,0x3fc5e343b43b40ef,0xe3bfc3e3b1e6b2e,0xdf5c5b550e1b8088,0xc5b7bf5bba1dfaa1,0x1b2881b1b52f52f5,0xe1b288221b1b221b,0xdf5ccd5b31b1b881,0xc11ab13311331aa1,0xb3b4b0d0d4b5ccd1,0xd0e5ccd5c5c3bdbd,0x1e5cba1dfcd5c5cc,0x5bad7d7b7d7b8088,0xb880e7dd3f5c5b5c,0x288227dd3f26b227,0x913317dd3f886b6b,0x55220020b110b900,0xf6b8a6b8aa809902,0x55228e1711e8ca1d,0x2b11ab1170e193f1,0x3551b45e3033542b,0x1b334bf6d2e36d2e,0x21b1b2245b20e33b,0x1b1b1e3b5e1b1e3b,0x32e1b51b55e1b4e3,0xe33b331b6e34bf1e,0xffdbe1b1e3b7e1b1,0xda1dfb0f3cdbc1b0,0xb60b0e70b3e730b7,0xbab0b5b0b6b0b60,0x660b6b60b70b77ab,0xb5b0b60b60b14fe7,0x44644eb0beb0b5b0,0x40403e41e5b64646,0xbee4545448b0e404,0x5b2e45b5e47c5e45,0xe01b003e5b1e1b1e,0x72b1df1b1df77552,0x1ea1e22e01b701e,0xf1000b1df20a020e,0x1e9f1eb0e1eb11c5,0x4aebaba255220021,0x13b3b0e1eb6e1eb4,0xeba255220021e1eb,0x20e0501eb1144aab,0x1b605200546c1df0,0x400200e20e050e02,0x5221e47c1dfebf4,0x201e7b2022e01e2,0x5f1155003e122050,0x1ea1e51e03e1e9fc,0xf4b1df1ab9c1df00,0xc1df12b1a1aa8b1d,0xb551e044a26faaba,0xb64bc1df64b660e1,0x62261b2001b1b64,0xb6bb1df61b260e8f,0xb12bac1b1b1e5657,0xb10b10b2bdb1dfe,0x17ac0ba0b0b2bac1,0xe5052e051e712beb,0x5755770071ea9e01,0xa0a3e050e050050,0xe01e75a5a3e02552,0xe21e01ea1e022551,0x1e200fe01e71e01,0xeb17173e1ebeb11e,0xeb1eb1eb1eb14141,0xabeba255220021e1,0x26e052e054330e4a,0x49b889b2e0202e,0x20050e0502245544,0x7b1b0e0e8f1e020,0x57b2e0205525207b,0x12beb1a9a220557b,0xf2b191aa91a1a10b,0xe41010cafa010109,0x1e7b1e0201e21e01,0x5ce01e41e03e21e0,0x1e51e05e11e03e20,0xfa1e504fe0de11ea,0x3b1df2b5e1a0a075,0x1e5020257b0a00ea,17]) KE LY LZ rfl (by decide+kernel)
def MV:=[U::E::A::GJ,U::E::A::Fs,U::E::A::G1,U::Ie,U::If,U::E::Ga,U::E::Kc,U::E::C::Fs,U::E::E9,U::Fy,U::GL,U::Gr,U::GH,U::E3,U::A::K::Fb,U::Fg,U::Fp,Ae::A0::F5,Ae::Ax::GK,Ae::Ag::GK,Ae::Ag::Iu,Ae::Ag::GH,Ae::Ag::E3,Ae::E::H::GW,[Ae,E,H,A,C,I,F,Z],Ae::E::H::JK,Ae::E::Gf,Ae::Kf,Ae::G7,Ae::E::GW,Ae::E::JK,Ae::AW::EX,Ae::G8,Ae::H::GW,Ae::X::E3,Ae::X::Fp,JG,JY,Ae::GN,Ck::Fq,D4::Fy,A0::GC,D5::FE,Ax::JZ,Ax::GC,Ax::FE,A9::Iy,A9::GM,A9::Go,Au::GC,Au::J1,Au::FE,Au::E::Ih,Au::HR,Bd::A::C::Bc::Fh,At::HE,At::H5,At::Fc,At::Hf,At::A::Dv::EY,At::Gi,[At,A,C,D,G,BA],0x5555555577447744::EX,D7::EZ,0x6060606060606060::Cl::EX,Cl::Fo,Cl::EZ,CG::Fo,CG::EX,Be::Ix,Be::E::An::E7,Be::Gr,Bl::GC,Bl::Fw,D9::FE,Ag::GC,Ag::G5,Ag::FE,Ag::As::GH,Ag::H4,Ag::H::Y::Fp,Ag::F1,Ag::HF,Ag::H::HU,Ag::H::JP,BY::Hy,0x9a9a9a9a9a9a9a9a::EX,AE::GC,AE::FE,Az::Ip,Az::HE,Az::H5,Az::Y::FG,Az::IT,Az::Di::EX,Az::Fc,0xaaaaaaaa0afa0afa::EX,Eg::H5,B0::Ip,B0::HE,0xaaaaaaaa3a3a3a3a::EX,AJ::HE,AJ::H5,AJ::Fc,AJ::Hf,AJ::A::Dv::EY,Cn::IU,Cn::Fv,E::Bo::Fc,E::BH::FL,E::0xbcbcbcbcbcbcbcbc::GB,E::As::Gf,E::As::H::HH,E::As::FG,E::H::X::Fe,E::H::X::EZ,E::H::X::Ge,E::H::X::E8,E::H::Bb::Fe,E::H::Bb::EZ,E::H::Y::HH,E::H::Ak::Fe,E::H::IT,E::H::Ak::FB,E::H::Ak::Ge,E::H::Ak::He,E::H::Ak::E8,[E,H,Ak,C,D,G,R],E::H::J7,E::H::A::A8::E8,[E,H,A,K,J,C,I,F],E::HQ,E::H::IJ,E::H::JL,[E,H,A,J,Av,I,F],[E,H,A,J,I,F,Z],E::H::A::Jr,[E,H,A,J,I,F,Aw],E::H::A::J::IK,[E,H,A,J,D,G,AM],[E,H,A,J,D,G,AK],[E,H,A,AF,D,G,R],[E,H,A,C,BO,I,F],E::H::Ih,[E,H,A,C,Bj,D,G,F],E::H::Ib,E::H::A::Ji,[E,H,A,C,I,D,A1],[E,H,A,C,I,D,AK],E::H::FK,E::H::A::Kc,[E,H,A,C,D,G,F,0xfffffffff3c0f3c0],[E,H,A,C,D,G,AH,R],[E,H,A,C,D,G,AC,R],[E,H,A,C,D,G,BA,R],[E,H,A,C,D,G,DF,Z],E::H::A::IQ,E::H::A::IP,E::H::A::Hx,E::H::A::Hz,E::H::A::Ht,E::H::AX::E8,E::H::Ex::EY,E::H::A8::Ge,E::H::A8::E8,E::H::K::GD,E::H::Bh::E8,E::H::FD,E::H::C::Ai::Fs,E::H::C::Hz,[E,H,C,Aa,I,D,F,R],E::H::IQ,E::H::Av::FP,E::H::Ai::FT,E::An::FG,E::An::A::Ap::Gy,[E,An,A,C,I,F,Z],[E,An,A,C,I,F,Ah],E::An::GE,[E,An,A,Aa,I,F],E::Bg::Fc,E::X::Fc,[E,X,A,C,AZ,D,G,F],E::X::HA,E::X::C::Hc,E::X::Hl,E::CK::E5,E::Bb::Ke,E::Bb::EZ,E::Y::Ak::Fk,E::Ak::Fc,E::Ak::Gt,E::Ak::FB,E::Ak::Hd,E::Ep::EX,E::Ep::EY,E::Aq::Fc,[E,Aq,A,C,EK,D,G,F],[E,Aq,A,C,I,CZ,F],E::Aq::Hl,E::A::Es::Gy,E::A::Ay::Eu::GG,E::A::Ay::AL::GG,E::A::Ay::Ao::GG,E::A::Et::EY,[E,A,Et,C,D,G,F,A2],E::A::Bf::I2,E::A::Bf::G1,E::A::0xdfdf1010dfdf1010::GG,E::A::AL::HA,E::A::AL::I2,E::A::AL::G1,E::A::A8::E8,E::A::J::AF::Gy,[E,A,J,AF,C,D,G,Z],E::A::J::Ao::Gy,[E,A,J,Ao,I,F],[E,A,J,C,I,F,AH],[E,A,J,C,I,F,AC],E::JL,[E,A,J,C,I,AM],[E,A,J,C,I,A1],[E,A,J,C,AB,F],[E,A,J,B3,I,F],E::A::Ez::Gy,[E,A,AF,C,I,D,Z],[E,A,AF,C,Cs,F],[E,A,AF,C,D,G,R],[E,A,AF,C,D,G,A2],E::A::ED::EY,E::A::ED::Fh,[E,A,Ao,C,D,DD,F],[E,A,Ao,C,D,G,AC],[E,A,Ao,C,D,Cv,F],E::A::Ao::Kd,[E,A,Ao,D,Cv,F],E::A::Ao::G1,E::A::C::0xf0f0f0f0f3c0f3c0::Fh,[E,A,C,Bc,I,F,AH],E::A::C::BO::Fs,E::A::C::0xf3f3f3f3c000c000::Fh,[E,A,C,EF,I,F],[E,A,C,Bq,I,F],E::A::C::Hc,E::A::C::Av::Hx,E::A::C::Av::Ht,[E,A,C,Ai,I,F,Aw],E::A::C::Hz,[E,A,C,0xff000000ff303030,D,F],[E,A,C,Aj,AB,F],JI,[E,A,C,D,AB,0xffbababaffbababa,F],[E,A,C,D,AB,F,Z],[E,A,C,D,AB,F,Aw],[E,A,C,D,AB,F,Cx],[E,A,C,D,Cu,F]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P5:LevelN true KA 7 MV:=levelStep_fast (nl:=284) (nx:=L0) (decHints KN 8166 [0xab1aab0ea731dfaa,0x5b1df6b1dfeb1eb1,0x525202027b7b1a1a,0x1a1aa8b1df731dfa,0x7b7b0101aaeb1eb1,0x1e726fa52520202,0xe71e55e01ea1e57e,0x1e56e07b1df5be01,0x255001e574b4b7,0x271b2ad6f9b1dfa2,0x21e5a74b720021e5,0x5005a21b21b2001b,0x550044b4b402022e,0xb2e8f001b221b1b2,0xb21e57be6fab1df7,0xb44b4200221b41b1,0xb21b1b26e5003e54,0x2b1a31dfa02021b1,0xb10e0ba12b1a2ba1,0x50e20202007b7b10,0xb2b0ea85fa2b0052,0xbebac2b12b12b12,0x20215fab1df10b1,0x2bdb1df85f2b5252,0x10e0b2b12b112b1a,0x52020262fbb1df10,0x1010102baa0b0b52,0x10100baaeb071010,0xe170e10a50024e0,0xb70b1e10b1e10b17,0x6d446d2e11d1d6b6,0xfac1dfab6dbbbb6d,0xe1c51dfebfab041d,0xb60b60b10b3e10b1,0x62b0bac0b4b0b6b0,0x336b1c5f2e179e16,0xdbdb3b4b1d1d4b6b,0x66b172e1c5f1e13b,0xcac2b4b1d1d4b6b6,0x1bb1416d711eb2ba,0xbb6c1df1ac1ab1bb,0x1eb172b2b1c5f3e1,0x1ab1bb1bb1414eb1,0xfeb11c5f711441ab,0xbbbb6d6d446d4c1d,0xdfabe7f9c1dfab6d,0x7bb72d74741175c1,0xebbbeb446d7ab7ab,0xdf6debacebabebbb,0x46d4ab429fbb47c1,0xb666b7e1ab6dbbab,0xbacac2b4b1d1d4b6,0xeb2b2eeb66eb1e12,0xb6bc1df4b9e12beb,0x4b1d2b66b62b6bb6,0xf1c66b0e6334662b,0x6266b26652f65d1d,0x6b62e6b1c1c7b6ec,0xc64bc61b4600266b,0x61b641b604402641,0x244244bc1c224f9f,0xc0e1bbc22bb9c52f,0x1df1c0ebc1b1bbc1,0x23e0df0ebc1cbccc,0x1dfbc1c1c173ebc2,0xf643f9f1c11331cc,0x321b458fcc1df637,0xc68dec3e0df5b1c4,0x7b823e0df3e0df61,0x787b66581df6d1df,0xdfbc45bbc47d1df1,0xfc1df28afbc10ec1,0x6b66bfbf62066061,0x1c0d0d1c46202336,0xe61c5bf6d1c1cf9f,0xec6bfc1c6b6cd1c0,0x1b01b1c1b1cec1c,0xfc1c2045b2fcfc1c,0x8ec0efc7bec1c7b2,0x2026622f8dd0f7b8,0xf8d8d1c41c48d8d6,0x8d8d01b01b8d2d0d,0x28d28d8d1b01b266,0xb6332b6332b668d,0x993b66b6fb0e0b33,0xdf6b60b0b66b66b6,0xdbc1b0f36b0e61d1,0xb63662d1dfb0f1cc,0x7f6cd66b0e6fc666,0xd1df66b66b0e65b3,0xe66d58f2d1dfec66,0x3113316b6b62e6b0,0x3d1df1ccdbc66b13,0xcd1c11cd13311331,0xdbdb3b4b0d0d4b1c,0x1cec0e1ccd1cbc3b,0xe1c4d1dfcd1c1ccd,0x6b66b636b366bec0,0xbfc66b61f0e6fc66,0xf3d1df66b66b60d6,0x6d65bf6d1c1c4d1d,0xf6dec6b1efc6b6cd,0xfc1c6b6cd1c6ec07,0xc6b61cec1cec6b0e,0xfc6bec6cd66bfc6f,0x13311331fcec6bfc,0x63b66b64b0e0b117,0xb0b66b66b1c1c6db,0x666b0e65d1df6b60,0xc466b6d1df6db33b,0xb11712200404f501,0x624b4b0e6acf1c6a,0x6ec6266b0e2606c6,0x6b6b664b4b64667b,0x643b666b60e364b6,0xe61b66b6b60e6b0e,0xc6261b246652f000,0x331b1b0e64667b6e,0xb60e1b641b661b66,0x36556244b63531b1,0x4b246546004b4034,0x41c41c47b5e24242,0x33424b7b41e20204,0x46003e2024202200,0x41b0e460e4641b0e,0x40441c47b21c4246,0xbbbb1e07b441c0,0x70b071e1ec1e02f4,0x6b110b0b7710b10b,0x5004556657f4b60b,0x4b6466464b465046,0x57f0e64b0e64b664,0x36653054b4b64b66,0x235540343345b004,0xe45b0e4889b25b4,0x445b46457f61e45b,0x201e602266553e5b,0x6264b220624b4b60,0xb664b4b64664b64b,0x3b664b60e36554b4,0x4b4b50e4b660cf64,0xb0bcc2271170070b,0xcf6b670b1170b0ba,0x52f00660661b0e60,0x1e67b6ec6261b266,0x1b645566330e1b64,0x1e400441e1b660e,0x7c7c7b281f81f240,0xcf64481f441b47b,0x1f47c7c433430e64,0x2664006467c81f8,0x4664b64b6264b220,0x6b54b0e6464646b6,0xfd31c0e2b32b3655,0xd4b5e18d2bfd8d3,0xdf4b8d3b993b4b0d,0x30e432b2b4bbbad1,0xe0bb20220e40431c,0x3b883b2022e01e20,0x200e21e0200bb00,0xe27e00e737322020,0xd1df20223e0a99a1,0x3f42df21e300300b,0x20220020024e327e,0xe21e022022020202,0xe43433e23b883bd,0xe01e23e024e02022,0x2028800200e21e81,0x1e91e2be00e73732,0x21e01e73e0992200,0x1e91e204fe01e71e,0x21e01e71e01e27e0,0x1e91e204fe01e71e,0x21e01e71e01e27e0,0x1e91e202fe01e71e,0xb1e34b444b1e27e0,0xe51e3b1e35b1e1b5,0xb43b1b2e341b45b1,0x3531e51e3531e543,0x11e31b1b5b1b1b5b,0xba2cccc22002173e,0x107e14470e1adbd,0x211000e11ea1e21e,0x1e41e03e21e43e0,0x1e3b1e0201e200fe,0xb179e11e03e2020,0xc0b4b0b6b0b60b6,0x660b110b70e12b0b,0xb1d1d4b6b666b5e1,0x76741e12b0c0c2b4,0xb9e17ab72b71d74b,0x62b639f6b6cd1df4,0x60e062b4b1d2b66b,0x64662622664b6006,0x4b410f0e64644b44,0x101014b4b64b46,0x5b62b0b1e10b5b22,0x170e170e166dd1df,0x6112b0b1e10b110b,0x66257f40e6abf40e,0x601f6264b0e2606c,0x64644b66440e647b,0x4b4b40e6464b6646,0x6cd1df1c6464b4b6,0xfc660e3664b64b0e,0x4b464b444b3b65c6,0xe6464b4b64b0e60e,0xc6265b281f664000,0x6445b1e61b647b67,0x65b5b46461b65b0e,0x42246578f6005b5b,0x7b401f45e21f1df2,0x41e24202024ed1df,0x2200e20033424b7b,0x45e201f2ec1e2420,0xbc4b4b24b5488f4b,0x4b4b24b24b46f1df,0x1df4b44b44b424b4,0x24b4bc4b24b4b4fd,0xb44b4b424b44b4b2,0x4b2424d8fbc201f4,0xb22ec01f01fec24b,0x4b4b2ec2bc224b24,0x363431b36004b4b2,0xdd1df6441b1b4644,0xb40047b47c4245b2,0xb5b0e04052f7b445,0x1eb2e5b0e40052f5,0x6346b631311c441c,0x36b60bb32df14031,0xd32df3436ed1df71,0x1df1c40f9f346b66,0xbc11c111ced1df5a,0xcbc1c71c3e1442df,0x4b1cbbbb112b2b41,0x34b31c34b1cfd1df,0xc4b4b1e45e4b1c4b,0x4b7b7b4b4bcc1df1,0xbbb0e4bfd1df1c0e,0x452e41e0440e04b4,0xe422445b4229c45,0x9c3e41e047b0e47c,0x40447b2e42445b42,0x25b5b20404020204,0x5b25b5b27b9cbb7b,0xe11e71e21e05e15b,0x6551e27e09e19e01,0x257f46000e630323,0x37b601f6264b2206,0xe365544b6644366,0x4b54b4b40e6464b6,0xb26640066066464b,0xb0e64667b67c6265,0x65b5b46455663345,0xe10b0e10b5b5b61b,0xb0e0b60b70b70b72,0x4b60b6b1170b0b75,0x64645c640e60e1df,0xb64b0e6460e44b44,0x43b6865b0e680e65,0x1df0e64b464b40e6,0xe71714b4b64b660e,0x5b0b6110b7717710,0xb60b773b990b5b0b,0x998661e1df5b60b5,0xb5c5c3b43b485b86,0xfb5b6440e65c8fbf,0xe85b87d686885bfb,0xb88fb87d887c8661,0xb995b90e5b15b1f,0x79971e5b87780b11,0xe488995b5b880b0b,0xb4645b665b435b61,0xb5b85b845b5b45b5,0xb40e1df6465b4465,0x64883b45b45b64b4,0xb6865b5b65b5b688,0x3b6865b5b65b5b65,0x40b1e45b5b85b85b,0x40b1e91e486680b4,0x60b1e91e486680b4,0x881e92b0b2b0b60b,0x7710e71715e96886,0x5b0b5b0b6110b771,0x60b5b60b772b990b,0xb0e10b662e1df5b,0xe0b60b70b70b72e1,0x60b6b1170b0b75b0,0x4643640e63e1df4b,0x64b0e6460e44b446,0xec6865b0e680e65b,0xdf0e64b464b40e64,0x4fe74b4b64b663e1,0x92b0b2b0b60b60b1,0x2df445e96886881e,0x20e04b2202e43b13,0x3b883b2022e01e,0x200e207b002004b,0xe01001717122020,0x221e0a99a1e2011,0xb44e2002004e1df2,0x20025b8843e25b45,0x202020202202200,0xe43e23b883bde21e,0x1e20e080024e0223,0x28800200e21e81e0,0x13e01010e7171220,0x99220019911e201,0xe01e71e21e01e73e,0x1e27e01e91e202f,0xe01e71e21e01e71e,0xf200a0ba0b1e204f,0xe300e31e26e05e1d,0x3002e3400640e360,0x46649b686264b20e,0x3b4b64b64b334b4,0x420d3e4040e0440e,0xe00e47b2e42440d,0xd4220d45452e4504,0x47b0e40d0e422440,0xbb20404020204404,0xdf7c27bbbbb7b2bb,0x228e1eb17c7b26e1,0x2df10c442b2b1155,0x1eb5b4492f8bc462,0x902022bdb8af00bc,0x378f720073110b1a,0x1c420051b3554b64,0xb111c1e11c178f1b,0x31c70e31c111c111,0x1b9e1df3b3b551b3,0xb55111b1c747f1df,0xb4b431c345588f51,0x1c4b1b1b4b01c434,0xe1b0e31c2e1b5455,0xb1b40e53b5c5c3b0,0xe588f1b51b51b1c1,0xf01793f10b11b1b1,0x1b4534b64a4fae1d,0x10e014ae1df20e05,0x667d5c0af0ba208,0xb667b20607b8fbf8,0x2b0ba90b2bdb0af6,0x112b2b0b0b110e0b,0xe0b02b0b0b6b2e0b,0x661cf6b60e0b6b60,0xb0b990ba0e2b0b0b,0xe0b2b0b990b0b990,0x60b0bc11df6b0b61,0x60807d7d6b6b441e,0x6b6b6507b6682e65,0x66b661cf0e66b6b6,0xb992b2b0b0b6b6b,0x60b2b60b0b2b2b0e,0x12810101eb43fdb6,0xf00520e064b4bb00,0x4b4b34b626a1df8a,0xdf254346861df1c6,0xf47f46405524b4f1,0xcfd1dfed1df4b699,0xc1c0e61c69f6d4b1,0xec1cec6bfc1c6b6f,0xfc40e31c444b4b1c,0x5088f1c78f3b3bfc,0xc2fcfc4fcfc424b0,0xbec1c7b2fc1c2041,0x434b5b3ecfcbbfc7,0x27d4b7c10f33689b,0xb868f5c565628fec,0x26646f5f1df9b667,0xb1c4b5b4b41c4505,0xc4b1b1b561b1b4b4,0xb1b1b5440e31c551,0x8f41b8f1df1b43b3,0x541b1b2505088f57,0xb1b5ec57b51b520e,0x1f7b4b7b4b01f1c1,0xb47b401f1c01f1c0,0x77f40e31c4b4b0e7,0x401f61c6aafec77f,0xfec77f77f477f77f,0x1c01c001f1c01f08,0x77f01f21c2bb77f2,0x332df4401f21c2ec,0xc41ea2f01f01f89f,0xe8d0fb5f46f1c41,0xb683f7b6a2fa2f7b,0x2fa2f7ba2fa2f1e7,0xf05083f251df83fa,0x2fa2f7b0a2f2adb2,0x432df66a2f2a2f2a,0xf554b5541e1b0e4b,0x57b9b9b0e1b0e866,0x83f1e1b9f1df1b7b,0xb5521b1b51b55050,0xee1df0ba081c1561,0xf111b0e1411532df,0x551b8847878711f0,0xdf54551142b71b47,0xe1411632df55fe1,0x847878711f0f11bc,0x142b7bc475b5bbc8,0xb440f1df4b42d2d1,0xababaabab0bab0b0,0xba0bfb0b60b99a0b,0x4a42df6bfd4661e0,0xb0df5b0df6ba9f6b,0xb6b23e01b1b6b6b5,0x1b1b07b6b5cf7b26,0x6c6b66b6b01b600,0x42df732df443e6b0,0xe01b222e4002e4b,0xb0e01e7b1e21b01b,0x7b07b02022e0e3f1,0x1e7b1e21e06c060,0x12df1910b2bac0e2,0x4b5c10b10b0b2ba1,0xdf606067b81b81c4,0xb5e43b832df44ee1,0x1b5b545520f441b4,0x3b5b41b0e8445b1b,0x47d441b440e53b88,0xb1b1e5fe1df451b5,0x2202e43b932df441,0x3b2022e01e20e04b,0x7b002004b003b88,0xbcf44220200200e2,0x4b20f444b4b5e45c,0xe8445b4b4b5b0e4,0x410f88ec5b4ec1df,0xe4b47d444b444b4,0x64b4b44b440f1df4,0x446046464c42df64,0x7b67b62e2025e066,0x23e0221e056f61e0,0xbdb005207b67b61e,0xb0b0b1910ba9eb12,0xba90b2bdb10aabd,0xabdb10ba90babdb1,0x9ab7f5bdb10ba90b,0x120e1b32df1ab7f9,0x20bc7711f0f1121e,0x5112f0f22b6e20bc,0xd32df4221f1df225,0xb4545520f441b4e4,0x441b4500510f10f1,0x1e52251b544211df,0xe00e4e32df441b1b,0xe3f01e43e21e042,0xe7b1e2a1f00b1df0,0xe022e07b2e024e01,0x2baababf32df3e22,0x2baa2f1dfa1a11aa,0xdf467b7b55220b11,0xe41e25e040644042,0xb67b62e23e056f01,0xe26e04c24e027e07,0x506821e062204661,0xbc142df220201e20,0x11bc43fbc05f2121,0xe1eb13e21128af00,0x8af0e1eb1211eb1,0x3f1df1e2110228af,0x4b5bb54b4b4bb422,0x8af4b4b1e04bbb2e,0xf1df22e4b05fc1df,0xd5f74b4bbb4b24b3,0x4664f1df1107110b,0x20220e0622660546,0xf1df6220201e2050,0x1b66c81df4342df4,0xc240040cf648f1df,0xe07b47c424c44c4,0x65f1df6266b20e1b,0xc1b2e3f1b004c67b,0x7f69f1df1b624c64,0x7b07b04c24c021b1,0xf0a0b4c7b24c4c20,0xb2b2b110b0b5f1d,0x110ba0e0b12b110e,0x442df11bb1df662b,0xfbcbcf0fde1bc2e1,0x9c9c22442744211d,0xc21e12bf0ff0f2b2,0xbbc22bbcbc2b29c9,0x2424b2bc226f1df4,0x710b77d5f2b29c24,0xf71b71b77ab77671,0xb4ab0e1b22777f1d,0x1ab642df448f1df1,0xdf1b1b2ea1bab1b1,0xe0b1b1b221b1b9f1,0xf1df0b0b00b10b00,0xb2241c040e0441ca,0x2e022001b0060047,0x7b07b020201b062,0xb47b47c1c7b7b1e2,0x1dfecbbbb44330e7,0xc31f7c441b61b644,0xc31f31f01c07c7ce,0x2ec31f1b61b6dafe,0x4e1df0422447c21c,0x6221e0bd1df0400,0x6221e07b020e01b0,0x17107b2000e21b00,0x9a1e20110e010017,0xbf1df20221e0a9,0xb2e01e43e25e01e4,0x24e01e1b1e2a1f01,0xb0e4063e22e026e0,0x3f445b4545b1e435,0x532540040e34255a,0x5b1e4889b25b4203,0xe5b1e545b41e544,0xb334b4b2e34b01e3,0xf1df20e33b1b0e31,0x578f0044012df1be,0xb889b21b1b200e52,0x1b41b002df1b41b9,0x1e1b2e588f578f1b,0x1b53b1b0e5331e3b,0x77136d0df7c2f1b,0xef1df37171b9e1df,0x31b8e31b2e34b1e3,0xbff1df1b1b1e33b3,0x3b1e1b1e588f50e1,0xb1e51e1b3e50e31e,0xfc2f3e1b1e53b551,0xdf13c2f31776d0d,0xe1dfc2f370df316d,0x31b1b1e77f1df1b9,0x13311bab71313c2f,0x1b3bdbdb3b1b551b,0x17c2f1b1bff1df1b,0x2271b00ab7317173,0x7551b13317131373,0x44002df1b47db73b,0x33b331b6e36bf5e3,0x441b8b1b303304e,0xb42e1b5b51b51b5b,0x43b43b40e1b45b41,0x1b5b1e1b5b1b1b5b,0xf001df701b1b5b1b,0x7765571b4b3e70e0,0x205502e50500e5ab,0xf304455afbfba200,0x41b554b1e43603a4,0x330305033520f466,0x221b0e04221b1b20,0x1e5441b4559b889b,0x3f3434872bdb1b1b,0x7b2660e7dd3f7dd,0x6557d067b227d9d0,0xf7b7b055227dd3f2,0xad7d1e867d1cf60a,0x3f7b7bd3f7d7dd3f,0xfb7b7b47d45c47dd,0x8fbfb9b9b0e87bfb,0xfb87d7c87d7d887d,0xb990b0b992b9fb88,0xb0b992b988990b0,0xfbfb0b0b222bfb22,0xa92baa2b31318899,0x20b110b990900e9,0xb2ba0b0990255220,0x9a3e9afbafb86680,0x680b2b2b0b1e2b88,0xb2ba0b1e91e2b86,0xb60b1e91efb8668,0x86881e92b0b2b0b6,0x4b43842df345e968,0xdf2551e1b4b4b35b,0x2583f001b0e9b202,0x7b068221b1b200e5,0xe583f1b1b302df1b,0x57b1b1e50e81b1b1,0x1b0aa1ebab3b1b1b,0x3b5c3b5b202df81a,0x1b1b4b4b3b5b4b5b,0x21b1e8221b1b23e5,0x1b1e81b1b5528820,0x942df1b80e585588,0x9a11a22a1b0011ab,0x7c1b1b302df1b1b9,0x7b887bbe1b5c7b7b,0x887b7e1b08801b1b,0x51b1b00e1b8b1b7b,0xb883e1b881b1b51b,0xb7a4b1b1b81b81b1,0x1b1b3e505054b74,0x75500ba02002055,0x770b0e75e0f0b75,0xba0b5e00e25253e,0x25253e03e70ba00a,0x10ba0050ba55e00e,0x2200201101212313,0x201e20b0b0220255,0x49e265b44b5b6200,0x20020520225b45b,0x20e0322020202020,0x771e0de24b64b63e,0xe01e71e21e00e79c,0xf200a0ba0b1e204f,0x771e21e01e26e02c,0xe2de01e71e00e79c,0xa0ba0b1e01e23e01,0x9f61e323364e31e0,0x2202020e05052334,0x2009b6861e21e033,0xe30033223b63b63e,0x22e322e322e349f3,0xe20200200205202,0xb63e20e00e302020,0xd771e070de23b63,0x4fe01e71e21e00e7,0x2df200a0ba0b1e20,0xbb350e041e26e080,0x4b047b2244b3453,0xe01e23e021e04b1e,0x200200e29b889b1,0xf6b6b65c3430e622,0xb609b0667b7b902d,0xb66060232626b7b7,0x266b02df6b622e66,0xdb7b6b6866b50252,0x43622902df82b92b,0x205050022645c63,0x1e200221e030e202,0xe27b6861e25685,0xb8843e2645c64e20,0x2020520220020027,0xde20e0322020200e,0x44b81e1b3e27b686,0xe1df1b7b383835b8,0xb80e580607d87d5e,0x5081e581b51b2021,0x81e2551b2821b81e,0x202001e20038347b,0x650e6229b87e20e0,0x344d5c8d5c003e25,0x4d4db5fd0f7b7b38,0x824d4d880505883f,0x828683f864d4d9b0,0x4664d2824d885052,0x45b5b445b4d42df4,0xb5b45b5b41e55b5b,0xb445ba3f5b885b45,0xb45b1e5fe1df5445,0x85b4e58548810f45,0x5b85b2e55b1e55b8,0xb45b44e20025b5b8,0x20020025b8843e25,0x21e0202020202202,0x4e2004e24b884bde,0x27b43cf41e2641b6,0x2020202020200200,0x2e21b61b6be21e0,0x5b45b43e21e54e20,0x250550525002002,0xe51e23e51e020202,0x2e7b227b3e22e521,0x7c00f5c25c7c5c7c,0x27b027b7b887b27c,0x27b2e27b7b27b7b0,0xf0e7b20887b37b28,0x200f00f27b80e200,0x1e7b200f827b887b,0xe7b9b9b87bfbfb44,0x2dffb7b1e87b8fb0,0xb8902df0e80e7b91,0xd7b5b61e7bfb88f,0xb7c60e7c67b65b7b,0x7b6b7c7ce42df7c6,0x7b57b7b60e7b7c7b,0xb65e7b61e7b6567b,0x6612df7b26341df7,0x57b267b7b5627b7b,0x1e7b67b7b66b66b6,0xdb9db0b0e7bc02df,0xb990b0b99a0ba0b,0x9b0bdb96699fb0b6,0xbddfb0b22997b0b,0x2b313166fb0b990b,0xe9a991ea1a1aa91e,0x9125522002991911,0x1e92bfb2bfb1e819,0x1e8db2bdb2b1ea88,0xe81ea1e9db2bdb2b,0xe91efb1e81e91ea1,0x1e29e03e75e93e81,0xe01e7009922001e9,0x5e70099220099225,0xe21e059952552be0,0x2552be05e7001e91,0xba0b1e21e050ba5,0xe01e73e0d02df20a,0x91e202fe01e71e21,0xe01e71e01e27e01e,0xb1e204fe01e71e21,0xe26e04cf200a0ba0,0x11e0101003131771,0x552100199220e010,0x44b4b1b1b0019912,0xad1df8d4b44b5b4b,0xb0e506b07d8d7d88,0xb2021b1b1e500e51,0x909a8551b21b20e1,0x1014e031315cfa0,0x21e300122125521e,0x441e343342e346e3,0x4241e20240242442,0xe3b202fbb2301e32,0x2f3b21e420d0e421,0xb45b441e243b3b20,0x5b45b5b1e25b5b45,0xdf4ba3f5b45b5b42,0x24b4b26f1df4b1f1,0x10f1e2025b025b4b,0x5b24045b35b2a3f2,0xe5b21e5b21e4b25b,0x311e75b5b25b5b21,0x1df1b7ab73713c2f,0x7074701011b1777f,0x55210011bab71010,0x4e4012df1b4a99a2,0x1b47c441b441b41b,0x2df1b0e48f1df,0x1b7c433431e40404,0x1b240040012df41b,0xe1b41b7c1b7b21b,0x4d1f46b42e6460e4,0xe404040102df1b0e,0x40221b1b7c41b1,0xdf1b7b2361df1b22,0x41b1b4551b51ba11,0x1b9f1df1b7b7c41b,0xb01b0302df1b7b1e,0xe1b7b1b1b887b801,0x1b09b01b09b9b7b3,0x31311b7b1b21b21b,0xb1912b90ba0baa2b,0x220020ea191a9aa0,0x461e07b7b1991255,0xfe01e81e03e264,0x23e086861e0201e2,0x26b41b420021e03e,0x227b47c422420d6e,0x2200220020020220,0xe2661df1e2020200,0x1b6b1b7b524c251,0x47b0e2212df6e20e,0x52df7c27c47c4400,0x47b7b47c7b427c40,0x7b7b01e7b440d7b4,0xb7b007b007b02020,0x1df15f2007b7b007,0xb51e7b19f1e7b256,0x2412df7b257bbaf7,0xb22212df7b227b7b,0x241e26b4220e07b7,0x4b4b2e2ad0df40e,0xd221b61b6420202,0xd0df7b42040202e2,0x7b47b2e47ba11dfa,0x638f7b43cf0404e4,0x202440d7c41b61b,0xe47c2ad0df27b1af,0x7b1b7b1b7b4b41b0,0xe1b67b61b1b01b0,0x1b02021b27b551b5,0xf7c266461df21b20,0xad0df4ad0df47b1a,0x6b7b2fb7b20206e2,0x4e2212df221b61b6,0x227b27b1e207b020,0xb667b67c82f61e7b,0xdf7b7b6b7c82f6b7,0x67b61e7b60e7b912,0xb66b02df67e7b67b,0x7b7b67b6fb66b667,0x7b7b657b65612df5,0x1e7b67b6]) KE LY LZ rfl (by decide+kernel)
def MW:=[[E,A,C,D,0xffff3030cfcf0000,F],[E,A,C,D,AG,DE],0xaaaaaaaab8b8b8b8::EX,BG::Ke,[BG,A,C,D,DD,F],BG::Gi,BG::IU,BG::Fv,0xaaaaaaaacacacaca::EX,AW::IR,AW::Ip,AW::H::Kg,AW::HE,AW::Gb,Eh::H5,Af::Ip,Af::HE,Af::Gb,Af::Bp::EX,Af::H5,Af::Y::FG,Af::IT,Af::Di::EX,Af::A::Er::EY,Af::Jk,Af::HW,Af::Fc,Af::A::Hl,Af::A::F3,Af::Gi,As::G8,As::X::E3,As::X::Fp,H4,As::GN,H::Bg::A::Bv::FC,H::CJ::X::Fp,H::X::Y::Fp,[H,X,A,K,J,D,G,F],H::X::Fw,[H,X,A,K,Bi,D,G,F],H::X::A::K::Fb,H::X::K::Hn,H::X::HU,H::X::JP,H::X::K::H6,H::0xc8eac8eac8eac8ea::E3,H::Bb::E3,H::Bb::Ft,H::Em::EX,H::A::BK::Fp,H::A::Co::GI,H::A::Bm::GI,H::A::0xd5d5d5d5c4c4c4c4::EY,H::A::Dq::EY,H::A::CP::EY,H::A::CP::E9,H::A::Ey::EY,H::A::K::HA,HQ,H::A::HU,H::A::K::J6,H::A::K::J::FT,H::A::K::He,H::A::K::GD,H::A::K::F3,HF,H::A::K::Gs,H::A::K::F8,[H,A,K,C,I,D,F,Aw],H::A::K::Ga,H::A::K::Ic,[H,A,K,C,D,G,F,Ca],H::A::K::GY,[H,A,K,C,D,G,F,A2],H::A::K::F9,[H,A,K,C,D,G,A1],H::GX,H::A::K::Kh,H::A::K::H6,H::A::K::FP,H::A::K::Dw::Fh,H::A::K::Aa::H2,GL,H::A::K::IV,H::A::Ap::F9,[H,A,Ap,C,D,G,AK],H::A::Ap::H6,H::K::Hl,H::K::F3,Em::EX,CL::FX,CL::A::AU::EY,Y::FX,BJ::A::0xeeeeeeeeeaaaeaaa::EY,Aq::A::AU::Hn,Aq::A::AU::E8,A::Co::Fp,A::Bm::Fp,A::Ev::Fp,A::Ey::EY,A::K::HA,A::K::C::BO::Fh,A::K::Hl,A::K::F3,GX,A::Bh::C::Av::H2,A::Ap::J::F9,A::Ap::C::IP,A::Ap::Ji,A::C::EG::Fh,A::C::0xfaaafaaaf888f888::Fh]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P6:LevelN true KA 7 MW:=levelStep_fast (nl:=284) (nx:=L0) (decHints KN 2782 [0x1e71e21e01e71e0,0x7e0a0ba0b1e202fe,0x71e21e01e71e01e2,0xa0ba0b1e204fe01e,0xe01e26e0312df200,0xfe01e71e21e01e71,0xe01e27e01e91e202,0xde01e71e01e71e21,0xba0b1e01e23e01e2,0xe71e21e01e75e0a0,0x27e01e91e202fe01,0xe71e21e01e71e01e,0x27e01e91e202fe01,0xe71e21e01e71e01e,0x27e01e91e202fe01,0xe71e21e01e71e01e,0xa0ba0b1e204fe01,0xbdb1e26e0a12df20,0x6680b2b2b0b2b2bd,0xb2b2b0b1e91edb8,0xb60b1e91efb8668,0x86881e92b0b2b0b6,0x40b1c30b30b5e968,0xb6b0b60e0bfd0b3,0xc1c10b663b990bfb,0xb0b0e30beb0e0b1,0xbab3b0b6b0b0b33,0x6b12df6b60b6b61e,0xf0b0babdb0bdb0b6,0xb0bab5f0dfab5f0d,0x60b60e0b9390b0ba,0xb990b0bfb0b6b0b,0xf6b0b61e0bebabab,0x1c3630e60b0b101d,0xe6bb66b6b1c1c346,0x1df660e366fb66b0,0xb6b0e6d1f3b6861d,0x66b12df0e66b6b66,0x1df2b2b116b6b66b,0xb0b2b2bfb1dfebeb,0xbbbd1f1debeb6b0,0x330e0beb330b3ab3,0xb3b990bfb0b6b0b6,0x7cf6b60b6b60b0ba,0x1c0b0b1c1c0b0b66,0xb330b0b0e30b110b,0x98f0bab3b0b6b0b0,0x8cf6b60b6b110b0b,0x61c1c3461c3630e6,0x66b0e64b660e6b1c,0xb686a0f660e3664b,0x6b6b66b6b0e6d1f3,0x76b6b66b668cf0e6,0xbd9f1c9f0e10e2b7,0x1f1d116b6610b2b2,0xb3e12b2b32b36bbd,0x13b9964b61d66330,0xb3ab30b66bbbb661,0xb6110e0b1331ab0,0xbab3b990b4b0b6b,0x8669cf6b60b6b60b,0xc5c35c34b86b3393,0x4b0e65c885cfbfb5,0xe3884bfbfb4b64b,0xa1df8661e8a0f87d,0xbfb88fb7d887d887,0xb110b99dbdb3db3d,0x1e94bfbfb4b83380,0xdb8899fbfb880b0b,0xfb880b0b993db30e,0x4b83380b110b99fb,0x30e5c883e94bfbfb,0x7c81e685cfbfb34b,0x4bfbfb4b64b4b688,0xb88fb0e87d2e8338,0x660e16113630e2bf,0x4b60b3363e16bbab,0x166993b60d1d66fb,0xf6e367fa0f7e366,0xa0f222dfa0f62e3a,0x61bf4b4b8cf6a0f6,0x3b883b4ba0fa0f4b,0x864b0d6a0f6b60e3,0x64ba0f6a0f4b63b6,0xb3b8a0f80e3b683b,0xbab3ab3c2fabc2f3,0xb36b6b0e0bab98f0,0xd4b13310eab1313a,0xfa0f3b993b4b1d1,0xb3bba0fa0f222dfa,0x4b6d1fbbbb4b4b34,0xe4b7c1e4b7c7c0e6,0x83b4b334b3a0f6b3,0xb2bdb4b4bbb4b3b8,0xb86680b2b2b0b2bd,0x2b2b0b1e92bdb2bd,0x60b1e91efb86680b,0x883e92b0b2b0b60b,0x91df84f35e96886,0x64fd4cd1cbc4a1df,0x91df1ccdfdcdbc6b,0xb4b0d0d4b1c0ecd1,0xccd1c1cbc3bdbdb3,0xe0b440bfc0b0e1ce,0xbdb0b4b0b6b0b60,0x13b291df661c1c3b,0xb1e4172babab2b3e,0x1ab70e15b11f11f5,0xab4ab170e1ab771e,0xbc1311c442d1140e,0x311c4a1df179fcd3,0xe14a1df79f1cd341,0xfb0f16b67c32df30,0xdf3d1df344b4722d,0xbf1cb9f4b6b66d32,0x93f17170e1722dfd,0x193f193f5c1df0e1,0x4f242dfcd3cd331c,0x1b22df1a61dfeb18,0xf331cb0f0e31c2e,0xd22df113b3bbcbcb,0x1cb0fb0f542dfb0f,0xbb111cecb0f1cb0f,0x1c1cc22dfb0f1cbb,0xf06f4ba4fb9f2e4b,0x2d1df0e31c1c4b06,0xb3b5c5c3b4d1df1c,0xfb9f4b4be22df4b4,0x6f1cda1df1c06f06,0xb22df06f06f1cec0,0xfbbbb1c1cc22df1c,0x1df1ea1df2e1ec06,0xfd5f193f112b2bfa,0x2dfbb11b0f2b2bd5,0x78e173e171e1bbe2,0xb4b0b6b0b60b60b1,0xb70e170e12b0b8c0,0x2e1664b60b10b110,0x822df17ac0e63e17,0x4e16621f6b0e6761,0xbb7761a22df11ab6,0x2b72b6621f1d1e76,0xb2dbbbb2d1e47737,0x44e72b1e72babab2,0x1310bfd0b442d2d4,0x5b60b0e31e0b1413,0x3b0b5c0b5b0b6b0b,0x660b6b61e0b41c1c,0xd2d4b6d446d172e1,0xb72e13bdbdb3b4b2,0xdf132df2d116d2b2,0x60b172e10e2b7f51,0xbdb0b4b0b6b0b60b,0xe60b110b72e12b0,0xfc660e3665b4b64b,0xdf3b65c64b66b0e6,0x342df6732df4bb22,0xb6271df62bf66d66,0x6b6861df1c0e66b6,0xdf66b66b666b666b,0x1df2bf6b6bec6432,0x99fabf47f471df27,0xc6b6fc6363361f66,0xc6332df3b66bfc6f,0xc1cc22df722df3be,0xfce32dffc669f6d1,0xdec6b1efc6bfc60e,0x6b60efc1c6ec18f6,0x1cec1cec6b0efc1c,0xec6fc66bfc6fc6b6,0xb1e1fcec6bfcfc6b,0xb6b0b0b330b70e30,0xb0b70b0b711c3b0,0x5c66acf6b60b6b11,0xdfd1f3b332df3b0b,0xb0b432df131df642,0xb70b10b10bab0ba,0xb6b0b6b0b60b60b,0xf0dfabab0b0bdb0b,0xab5f0df70b0b1ab5,0x660b0b21f6b0b60b,0x4732df10b759fcd7,0x6d6b664b6d46c1df,0x66b0e64464b666b4,0xc65d1df660e3664b,0x6b6b0e644b1c3b65,0x66b66acf0e61e6b6,0x666d1df5c20f6b6b,0xdf04f6d44332df3b,0xd1fcd3b4b6d1c132,0x10babdb766b432df,0xbdb0b3bdb70b10b,0xb0e0bfc5c5b10b3b,0x5b2b340bfc443b3d,0xb0bab33b0e0bfc3b,0xbb4bcd44cd172e10,0x75e13bdbdb3b4bbb,0x2dfbb11532df1e2b,0xb6d446d172e1bb83,0x13bdbdb3b4b2d2d4,0x2df2d116d2b2b72e,0x4622df172e1eaf93,0x2b4b2d2d4b7d1df4,0xdf1e2b75e12bdbdb,0x1e1fafbcf2d11632,0x4bcd5c5ccd13a1df,0x712bdbdb2b4bbbbb,0x172e1bbd1f1d116b,0xd5fd5f173e12b2b7,0xbd32df1d116b2b2b,0x1df71b1df0e759fb,0xd77477d5f7abab2b,0x32df2d41d714ab71,0x12b2b4416b1e144e,0xebf0e44b446b1147,0x4667c7c6d47c1df4,0x4fc446d46d6d446d,0xf1c5f1e16d6d4bb4,0xf441d114172b2be9,0x5b1e4172e12bac1d,0xe13bdbdb3b5bbbbb,0x144bb11472b72b73,0xb11f11f5b1e4172e,0x72b73e12bdbdb2b5,0xb172e1442d11472b,0xd0b1e74472b112b2,0x7d5fab0b0b6b60bc,0xb6b60b59f110b11,0x6342df6b60b642df,0x64bbc1df4b0e640e,0xe64b4b60e4bbb0e,0xb7e14b4b64b60e4b,0xc2b4b1d1d4b6b666,0xd74b76741e12b8c8,0xbfc4b9e17ab72b71,0xb66b62b4b6fc6b64,0xb181df5c32b4b1d2,0x1c45ccd5c5ccd5c5,0x4b0d0d4b5ccdcd11,0x73112e5c3bdbdb3b,0xb1c1db43fdbdbcd3,0x1df0e35c5ca4f3b3,0x3be0f0d0de0f5c92,0xc15c5cdbdb3bdbdb,0x2dfcd311cab3b3b1,0xf671dfeb1571df94,0xf3b3b1c41e4b842d,0x5c5c4b82f82f4ba4,0xbba1df5caa1df0e3,0x82f0e4b5c3b5c5c3,0x2f0e5c9a1df5c82f,0xec5cbbbb5c842df8,0x673362e164e163e1,0xb63b60d6b66e0f4b,0x71e166161161166d,0x63e171e1bb7760e1,0x70d1d77e0f4b7733,0x34346616177db73b,0x10e43360b7711344,0x6b4db43b46b44b3e,0xb76747e142b44646,0xdb1e17db72b71d74,0xdb2b4bdbdb4bdb66,0x5c6b65c4b9e12bdb,0x32b4bdb2b6db62b6,0x6fc6fcb42dffc63e,0xfc4b6471df4b4bfc,0x8e3fc1e31e3b4b1e,0x64b0d6fc6b65e3fc,0x64bfc6fc4b63b63b,0xd0e3bfc1e3b63b3b,0x131fd6b313177fdf,0x3311e6b713136b33,0xbdbdb3b4b6b6b4b1,0xfd6b6ba42df6b6b3,0xd7741e70b77c2f6b,0x13137331310e7ab1,0xb71d74b1331abab7,0xb44b42df2d47db73,0xbb1e44b40e646444,0xb4b7c44b40e4b343,0x3b43343fc0e44b44,0x749e14b4b44b45c4,0x7db72b2b72d74b74,0xbdb4bdb44db1e12b,0x12b2bdbdb2b2b4bd,0xb42b45c2d45c4b9e,0x44b1e62b4bdb2b4d,0xb332c444b33442c4,0x2c44b2c2c44b0e43,0x474147474112c2c4,0x442b147771df5b47,0x4113b5b3b2e5b0e1,0x33e4d42df5b415b1,0xb0e410f2c4e42c43,0x4b44b2c2c4b10f44,0xe42c8e42c2c42c5c,0xc5b1e45c3e42c01f,0x3b1e4d42df45b2c2,0x2c5b2c2c5b42c41e,0xe37e21e37e21e42c,0xe71e21e31e3b1e25,0x11e26e3f42df2331,0xe5b1e202fe1de21e,0xbe21]) KE LY LZ rfl (by decide+kernel)
def MB:L LN:=((MT++MU)++(MV++MW))
theorem Lh:LevelN true KA 7 MB:=(LevelN_append (LevelN_append P3 P4) (LevelN_append P5 P6))
def Lj:=toC16 MB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Li:880=MB.length:=by decide+kernel
def MX:=[BP::Q::E4,BP::Gj,BP::Gg,BP::E::Kg,BP::Fx,BQ::G2,BQ::E2,AI::Iz,AI::N::I7,AI::HB,AI::AO::E2,AI::AO::F0,AI::Hh,AI::Gz,AI::IW,AI::Cn::EX,AI::E4,AI::Gj,AI::G7,AI::E::IX,AI::GO,AI::Fr,AI::GA,AI::Fx,[AI,E,A,C,D,DD,F],AI::E::Gi,AI::E::IU,AI::HT,AI::E::GP,AI::BG::EX,AI::Gd,0x30f030f0::E2,Cy::Hh,Cy::IW,Cy::Fr,0x3f003f00::Gj,AT::Ki,AT::G2,AT::HC,AT::Kj,AT::GS,AT::FN,AT::Fq,AT::FH,AT::Go,Ac::Q::HB,Ac::Ki,Ac::Iz,Ac::N::E4,Ac::N::Fm,Ac::HB,Ac::Kk,Ac::Kl,Ac::Ir,Ac::P::EX,Ac::Km,Ac::Gu,Ac::HI,Ac::Ae::E2,Ac::Gz,Ac::B0::Fo,Ac::B0::EX,Ac::E::IR,Ac::E::H::FG,Ac::E::H::IX,Ac::FN,[Ac,E,H,A,AF,D,G,F],Ac::E::H::Fz,Ac::Fq,Ac::Kn,Ac::Iq,Ac::I9,Ac::Ko,Ac::FI,Ac::G7,Ac::E::IX,Ac::E::Ja,Ac::Gp,Ac::Gg,Ac::E::Kg,Ac::Kp,Ac::G9,Ac::Fx,Ac::G6,Ac::JS,Ac::E::A::Kh,Ac::E::GP,Ac::AW::Fo,Ac::AW::EX,Ac::Gd,Ac::Fy,Ac::E3,C1::GT,C1::E2,Cc::FH,Cc::E2,Q::O::N::FQ,Q::Ki,[Q,O,E,A,C,D,Z],[Q,O,E,A,C,D,Ah],Q::N::Am::F0,Q::N::I7,Q::N::E4,Q::N::Fm,Q::N::Gp,Q::In,Q::Jb,Q::N::Fx,Q::N::E::J0,Q::N::G6,Q::N::E::Gq,Q::G2,Q::Am::E4,Q::Kk,Q::Am::G6,Q::AO::E::Gq,Q::Ir,Q::HC,Q::Kj,Q::JX,Q::At::Gq,Q::AJ::Gq,Q::GS,Q::Kq,Q::FN,Q::Fq,Q::Kn,Q::Iq,Q::E::H::Gq,Q::Ko,Q::GT,Q::FH,Q::E::Y::Fk,Q::Go,[Q,E,A,J,C,D,G,Z],[Q,E,A,Ao,C,D,G,Ah],[Q,E,A,C,CT,D,G,F],[Q,E,A,C,I,EO,F],Q::E::Gt,[Q,E,A,C,I,D,Ah],Q::E::J0,Q::JS,[Q,E,A,C,D,G,B6],Q::E::Hd,Q::Fy,0xcfcccfcc::E2,Cz::Gz,Cz::G7,Cz::Gd,W::O::M::FQ,W::O::Az::E6,W::Ki,W::O::E::IS,[W,O,E,A,AX,C,D,F],[W,O,E,A,C,D,Z],W::O::Af::E6,W::Kr,W::In,W::N::Fx,W::G2,W::Kk,W::Ir,W::M::Gz,W::Km,W::M::GO,W::M::Fx,W::M::E::Gi,W::M::G6,W::M::HT,W::M::Gd,W::AP::E2,W::S::Gz,W::S::G7,W::HC,W::S::G6,W::S::Gd,W::Az::Fo,W::Az::Hp,W::Az::Ff,W::Az::EZ,W::FN,W::Fq,W::Kn,W::Iq,W::I9,W::GT,W::FH,W::E::Y::FG,W::E::Y::Fk,W::E::IT,W::E::Di::EX,W::E::A::Er::EY,W::E::Jk,W::E::HW,W::Go,[W,E,A,J,C,D,G,Z],W::E::J2,W::E::A::F3,W::E::Gt,[W,E,A,C,I,D,Aw],W::E::Gi,W::JS,W::E::Hd,W::Af::Fo,W::Af::Hp,W::Af::Ff,W::J9,[W,Af,A,C,D,G,Aw],W::Fy,0xf3f0f3f0::E2,0xfcccfccc::E2,0xfcf0fcf0::E2,Bk::Iz,Bk::E4,Bk::Gp,Bk::Fx,Bk::G6,Bk::E::Gq,BR::Ir,BR::Fy,O::AA::Jl,[O,N,M,E,A,D,F],O::N::E::GU,O::AO::E::GU,O::Ad::M::E::GG,O::Ad::Ax::E6,O::Ad::FF,O::Ad::E::H::GG,[O,Ad,A,C,Av,D,F],O::P::FF,JW,O::P::E6,O::M::Au::FQ,O::M::Ag::E::GG,O::M::FF,O::M::J3,[O,M,E,A,C,D,F,Z],O::AS::FQ,O::AS::E::GG,O::Bu::FQ,O::A0::FF,O::Ax::FF,O::A9::FQ,O::Au::FF,O::At::E6,O::At::GU,O::Be::FQ,O::Bl::FF,O::Ag::FF,O::Ag::E::H::GG,O::Ag::Jl,O::BZ::FQ,O::AE::FF,O::Az::E6,O::AJ::E6,O::AJ::GU]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P7:LevelN true KA 8 MX:=levelStep_fast (nl:=880) (nx:=Lj) (decHints KN 15096 [0x2ba19691dfa3ca0b,0xdc3df0ea92bdba1,0x2b92b12ba92b2bdb,0x69a9a14dfa9a92b9,0xba12b199fb9fb989,0x9a991ea1a1aa91e2,0x11b1ba0e5aa1e80e,0xe92bfb2bfb1e8199,0xdfa99a2e9db99881,0xdb2b1e85ea8e9b14,0x1ea1e81ea1e9db2b,0x93e81e93ea1e81e9,0x5c1f55453530e55e,0x505301e520e51b3e,0x1b1e51e4b8558b25,0xb2e81e1b1e55e83e,0xb1e81b2e8ee51e81,0xf2731df4fdfd4a27,0xe20029d1b1b0db0d,0xf0df280e2db265f4,0x92e275f3e27b6e2c,0x1909f2f991939391,0x5922120909123919,0x8822edb22db2e259,0x5f2d6f1e92dbdb22,0xbfb2288229296e23,0x292922822821e92f,0x551e0c0f21e0929,0x4f2e040f41e0331e,0x201e21e01e287e06,0xe81e064461e01e20,0x2df2b2e08686de01,0xb01100eb7010043,0xba01b200553e03cf,0xa2e00b0e077e6f02,0xeb701932df2b0e0,0x200553e02b0e0110,0xa1e24e00b1e7a01b,0x220e0a0e00b77a99,0xb701d52df2b0e0aa,0x553e02b0e01100e,0x91e27e01e7901b20,0x91e23e092e01e71e,0xe52df752df1e01e,0x1e793e055de070e,0xe71e25e01e91e25e,0x2e017001e204fe01,0xf21e0eb0df29e00c,0x1e71e0173df900b6,0xe204fe01e71e21e0,0x3df0e71e27e01e91,0x780e780e78c2e799,0x772c5b1e7c8ffb1e,0x2b0b60b60b14fe79,0x5e96886881e92b0b,0x9e08c2e0734df700,0x9002c21e0dc0df2,0xe01e71e21e01e71e,0xe27e01e91e25e09a,0xdf29e08c2e037001,0x71e09002c21e0f93,0x2fe01e71e21e01e,0xc7011e27e01e91e2,0xb02b009b0b011000,0xb77a04c200553e00,0xe24e00b7702e7db0,0xb220e00b00a990b1,0xfb2f2b2b8c0c00a0,0xa90babdb1ec3df63,0x2b2b99ac2b99a00b,0x9892b9a97f3df2b9,0x4ffb99d90dffb998,0x92baa2b2b72b7993,0xcc220020b000b99a,0x680b2ba0b099022b,0x9889a3e9afbafb86,0x8e92b998f3df2b5e,0xb2b2b0b1e2b0e9fb,0xba0b1e91e2b86680,0xb1e91e2b86680b2,0x81e92b0b2b0b60b6,0x34df71e05e968868,0x12f22e02c71e08,0x71e21e0a7e0004df,0xe01e2de01e71e01e,0x3e0a0ba0b1e01e23,0x23e02b008c7000c7,0xf90c14df200e14df,0x1e91e29e05e7d14d,0x6e072e01e91e21e0,0x93e0024df26e013c,0x1e71e21e01e71e0,0x1e27e01e91e202fe,0x1f2e02c41e0331e0,0x8b21e0d24df21e0c,0xe03e264461e087e0,0x201e28e025e01e81,0x5e03e202086861e0,0xf2e02c71e0934df7,0x71e0900527e0c14d,0x2fe01e71e21e01e,0x70e01e27e01e91e2,0xae0d14df6e0a34df,0xe21e01e71e019002,0x1e91e202fe01e71,0xe0b34df71e01e27e,0xfe14df2e0f93df71,0x1e09008b27e0024d,0x2fe01e71e21e01e7,0x1e01e27e01e91e20,0xa3df71e0c34df7,0x27e0124dff14df2e,0xe01e71e0a00534df,0xb1e204fe01e71e21,0x6e0a31df200a0ba0,0x28e02b0016e01e2,0xe71e21e01e71e090,0x27e01e91e202fe01,0xf29e00c2e017001e,0x900934df21e0b34d,0xe21e01e71e0a34df,0x1e91e202fe01e71,0x99d34dfdb991e27e,0xe9893930e90c992b,0xe986ffb1e976ffb1,0xb2bdb2bdb254df0,0xdb2bdb86680b2b2b,0x6680b2b2b0b1e92b,0xb60b60b1e91efb8,0x96886883e92b0b2b,0x7e0111e03300105e,0x8b21e0559e0d4f,0x1e41e00b440b1e09,0x1b0b1b0b02fe01e9,0x73df7001e97e01e9,0xe0073df0e0eb3e03,0xe0273df90020e023,0xfe01e71e21e01e71,0x1e27e01e91e204,0xe0e93df01013e037,0x1e71e090020e023,0x1e202fe01e71e21e,0xc7001e27e01e9,0xe0224df6b0e08c7,0x7902020e00b0e02b,0x922001e91e29e03e,0x6b341dfdb067b009,0x6844542d5d0f27b9,0x43b648483bec48,0xb42002ec640e5464,0x3444b0e2d5b2d5bb,0xb0e49c1e430e43ec,0x49b889b4331e44b7,0x41212241410e44b4,0x4f440201e43b04f,0x204f92f4404f1b44,0xfd4245b0e2409d04,0x11345b1140e304f1,0x2e4a99a1e5b13313,0x83b0e4082e492f7b,0x40804480e48b00e4,0xb3b0e483b1b0e484,0x3340e324485b4283,0xe45b44f7f2e40e34,0x34343430e4344881,0xb5e49b1e3443445b,0x9b889b1e5b488445,0xc621615b5b85b85b,0x5bbc4ec17361b64e,0xc0b21ac1441dfbc4,0x4ec1ac260b1b0b4e,0xbec1e15b4492f3bc,0xcec1141013b0b113,0x5122116c01122110,0x1ec0e1411ec1c121,0xbc33470e37117b1e,0x42d2d117bc475b5b,0x3bec48681e4e4f4b,0xec54640043b64848,0x6c042244b2ec645,0x30e43ec341c44c24,0xe44b7b1e44b4b1e4,0xdf0e3445b4b4b5b0,0x4b449b889b5b4441,0x44e4f40e4b444b44,0xb1b7171774b4b44b,0xb0e70073b0b71711,0x5b22002ec0b771b1,0x331a2e73131ab727,0x7a99a1e5b4114771,0xe4f7f5b45b5b447,0x283b428245b85b5b,0xb88b20e5b83b0e5b,0x3b3b5b5b583b50e5,0x40e325b5b85b5b28,0x435b45b3435b43b3,0xe35b435b45b34343,0xe4f4b445b445b9b1,0x889b45b45b44b4b4,0x9b4e5b884e5b0e34,0xa15b5b85b85b9b88,0xa2baa948fa2b2bac,0xe1dfbb66566b5a9a,0xdf69b66fd1df4669,0x20027b663e1df2e1,0x66b6b666b6b6d0f6,0xf6f8f650f5c65c6,0xe615f664f74f50f5,0x853e67b64f7b6885,0x836330e865886c0f,0x267b8671f8840f48,0xc6b5c6b0e8260606,0x866b6b64d7b7b6b5,0x5c65c7b7b5c2e8fb,0x5f7b65c3e866865c,0x688682e62e866861,0xa2bacaa2ba1eba68,0x13c2b0b0b2b2b54f,0x1e0b110b0beb2b0b,0xb550b60b60ba12df,0xe0b2b90b1e2b0b1,0xb2b60b2b2e0b2b2b,0xb2beb2bac10ea660,0x5220020ea2b2b112,0xbaa0b0b2e2b54f25,0x99afb2b1d2b6b662,0xf2b2b0baa0b2b2ba,0x6615f44fad2b2bf4,0x61166152dfeb617b,0xf6255220022b2b0e,0xb666b60b0ba0e6d0,0xe62b67c0df36f2b2,0x3617b1e62b0e66b0,0x522002662b61160e,0xe6a62b62b62b8625,0x8699862b62b0b0b0,0x862b660b60b2b62b,0xb2b0b0b0c0c0b66,0x60b60bab0b0b2b2b,0xb0c8c0b4b0b6b0b,0xb2b0b8c8c2b2bdb,0xb6b0b6b0b60b60e,0xbab8c2b0b09f8c0b,0x3b0e0c660b6b61e0,0x465b0babab0b0e2b,0xb11f6b5b0b5b640b,0xb8c09f8c5b6b11f0,0xb0b2b2b0bab2bab2,0xb2b6b2b1d2b6b662,0xb2b2b0b8c2b2b8c2,0xb6b1d1d6b6b666b0,0xb0b60b60b2babab2,0xf6b2b0b2b0b2b0b2,0xb66b62b6f8f6b6f6,0xb13c0b0b2b6b1d2,0xe0b710b0b2d2dfab,0xb255220020c2dfa0,0xb0b60ba0b90b0ba0,0xbaabaab1e0b6af6,0xb19b0b0b66a0e0ba,0xba0b110b0b30feb0,0xa0b255220020b0b2,0x60e0ba0b2b0bdb0b,0xb0b6af6b0b0b60b,0xbaaba2ba990bfbfb,0x3dfa866a0b0ba0b0,0x2a8a87780e38731,0x62badba8828cc220,0xfba6ba8a0ba2b0b6,0x6b8a6b686aa88998,0xdf1c669b661e807f,0x66153df65b466453,0x266b226c00b0220b,0xb6862b6db62b8d6,0x699a66b6fb0e0b66,0xb60b0b66bfb0df8d,0x4dfdb996b0e628f6,0xe980e9ab992b99d3,0xb0e95b0e9fb0e980,0x80b2b2b0bdb2bdb2,0xdb2e9db2bdb2b866,0x1efb86680b2b2b0b,0xb0b2b0b60b60b1e9,0xc0b5e96886881e92,0xb2b2b0b2b0b0b0c0,0xb6b0b60b60bab0b0,0xbdb0bdb0b8c0b4b0,0xb8c8c2b2b0b8c0b2,0xb6b0b60b60e0b2b0,0xb8c2b0b990b0bfb0,0xdb99660b6b61e0ba,0xe980e9ab992b993,0x2b0e95b0e9fb0e98,0x680b2b2b0bdb2bdb,0xbdb2e9db2bdb2b86,0x91efb86680b2b2b0,0x2b0b2b0b60b60b1e,0xb0b5e96886881e9,0x295b40b0be34df1c,0xb220b0093c0b0b2,0x6c00b20b0b6a3df,0xb8d0b20b6b0e20b,0x8d0b8c0b2bdb0bdb,0xb0b60e0b45f0bd7f,0xca0b0e90b0bfb0b6,0xdb0b3dfaa2bac663,0x2b0ba2b92b2b0b2b,0x2b2b0b0bac2b0e0b,0x2b3df0b0b12b0e0b,0xb6b0b6b0b60b60b,0xbdb0b2b0b4b3df2b,0x90b0b1e2b0b2b0b2,0xb0b60b60e0b2b0b9,0xe2b0b990b0bfb0b6,0xc0b1660b2b61e0b0,0x793df10b0bf34df1,0xb21b3dfea3df0e0b,0x6c00b0e20b06c0b0,0xbd0f0b2550e20b0,0xfdaf0b0bf0ff0f0b,0xe0b80b0bf4f0be2,0xba7b0e0b6b0e0b6,0x617f6b60e0b6b61e,0xb0b044dfab0b0b6,0xb2b3dfa0e0babab,0xb0b6b0b60b60b10b,0xb0bdb0b2c3dfa0b6,0xbaabaab0bab0babd,0x60b60e0b990b0ba0,0xb990b0bfb0b6b0b,0xb6af6b0b61e0b0ea,0xc3dfa2ba1eb660b0,0x2ba29f251df2bac5,0xdf466144df1c660b,0x3dffa3df69b66893,0x6c062266b27b663b,0xf5c65c6d0f64c260,0xb6b20f20f6f6f620,0x6b0e644f6c1f19f6,0x86628f0e680e6fb6,0x6b6b0e67bc1f7b68,0x66b6617f0e66b6b6,0x9b2b2b18c0c16b6b,0xb118c0c10eab0e2b,0xbdb8c8c2bdb0cdb2,0xb2b3c3c8c8c2b0c2,0x22ffb8d888dabab2,0x2b8c0e90c2bfb22f,0xaf2b2bab2b2bab8c,0x9fd11dfd11df36fd,0xb3df0b3c1e0b74f1,0xb2c3df0b0b4b3df0,0xb8cdb0bdb0b13c0,0xf0b0c0c8c8c0b09f,0xb6b0b60b60e0b54,0x61e0b27f3c3c0bfb,0x44dfebeaf1660b6b,0x8f2ba2baa11abeb2,0xf255220024d3dfa3,0x8fa2baababfafa27,0xb0b0baa27fa18fa0,0xeb2b0b17b7b1daa7,0xf2b0ba1e0b110b0b,0x2b0b25522002ed3d,0xaf2b0e0b1e2b0b0b,0xe387662b0ba0e0bc,0x2280090082294780,0xcc0e280e082a87b8,0x67b8db2bdb2b8828,0xb7bfb8a0b2b2b0b6,0x87b6ba66889987b6,0xaa92b2b99ac2b998,0xf3df99fb9fb98989,0x80b2ba0b2b95e2b5,0xb1e9fb2bfb2b866,0xe91efb86680b2b2b,0x6e92b9912b5e9881,0xb2b2b0b1e2b0e9fb,0xb2b2e91e2b86680,0xe91e2b86680b2b2b,0x92b0b2b0b60b60b1,0xc2b975e96886881e,0xa97f3dfa9a97799a,0xbaa2b9929cc22002,0x2ba0b99a92baa2b2,0xb1e9afbafb86680b,0xafbafb86680b2ba0,0x10b0e30b1889a3e9,0xb009330b2292b0b1,0x20b0300b20b0b220,0xdb0bdb0b80b2550e,0x5fa0b5c80b8c0b2b,0xb0b60e0bf4f0b0b4,0xc80b0e90b0bfb0b6,0x6b680b6b0e0b60b3,0x2b9942fdb9966a5f,0xfb9fb969692ba9ab,0xb0b2bdb0b814df99,0xb0baa0ba90bdbdb0,0xb0b0b60b60b0baa0,0xb1e9fbfb0b0b6aff,0x1e9fb0bfb0b60b60,0x99a3e942fdb0e966,0x680baa0b1ea8e91a,0xbaa0ba2e91edb86,0x60b60b1e91ea8668,0x886881e9aa0baa0b,0xa91199eb2b915e96,0x5598989a14dfa9a9,0x5ea92baa2e2b991b,0xb2bfb1e80e9a990b,0xafbafb86681e92bf,0x2b2beb2bac1881e9,0x4dfac51df0ea2b11,0x2ba29f25522002c2,0xa0e0ba0baa2b2baa,0x1dafba667b0ea2ba,0x6330e867b7ba99aa,0x67b8671f882c4883,0x63086262886fb82,0x5c7b7b5c0e88b286,0x3e86683efb65c5c6,0xefb7bfb644f7b65c,0xb61e807f868687b0,0x86866866a5f6fb6f,0xe9196868fb3e8fb8,0xe916e9ab992b9912,0xbdb8c2bdbdb2b112,0xb9db2bdb2b1e81e2,0xefb1e8ab2b2b3c9d,0x92bfb2bfb1e83e91,0xf995f3dfde93e81e,0xdb0b1edb18e9814d,0xb2e91edb86680bdb,0xb86680b54f29f0bd,0xfb0b60b60b1e91ef,0x8e96886881e9fb0b,0xdfa99a3e9411dfeb,0xdb2b1e85ea8e9b14,0x1ea1e81ea1e9db2b,0x93e81e91ea1e81e9,0x22e9a998f3df2bde,0xb0b2baa2b0e920e9,0x2e91e2b86680b2b2,0xa2b86680b2ba0b2b,0x2b0b60b60b1e9a2b,0x5e96886881e92b0b,0xcac0b3b0b0b10c0b,0x60b60b044df0b0ba,0xdb0b0c0b6b0b6b0b,0x1e0c0b8c0b0cdb0b,0x6b0b60b60e0bac0b,0xcac0b990b0bfb0b,0x99660b6b61e0beaf,0x942f42f99ac991db,0xb0e9fb0e9893930e,0xbdbdb0b1edb0e9f,0xc0bdb2e91edb8668,0x1e91efb86680baca,0xe9fb0bfb0b60b60b,0x93dfdb7e96886881,0xe942f42f992b999,0x9fb0e9fb0e989393,0x2b2b0b2bdb2bdb0e,0xe92bdb2bdb86680b,0xb86680b2b2b0bdb2,0x2b0b60b60b1e91ef,0x96886880c2e92b0b,0xbacac0b3b0b0b5e,0x60b474df0b0b8c0c,0xb0c0b6b0b6b0b60b,0xb60e0b8c0c0bac0,0xbdb0b0b6b0b6b0b6,0xe0bfaf0e0cac0bd,0xbdb660b6b60b0c0c,0x42fdb0bdc0edbacd,0xb5c630b36db0b42f,0xe0fdbdb0b0ddbdb0,0x666b0bacac0b6edb,0xb1edb6b1d1d6b6b,0xb8edb66db0bdbdb,0xdb0b6b0b6b0b60b6,0xdb65c6b65c6bdb0b,0xa2616eb11edb6db6,0x2552200261162b26,0xf0df0bf22b62260e,0xe264e266e2626224,0xe92b99193939193,0x591e2090922a9191,0x2b2b6db222b2e259,0xdb2e922bdb226626,0x2266229296e22b26,0x2922822821e9262b,0xb344df1c0b792929,0xba0b0b693df70b0,0x2002a0b0b3e3df00,0x1b1b0b1b0b20b1b2,0xb80b1d0df461df0b,0xb1b0b60b60e0b1b0,0xba1ba0b990b0b1b0,0x1df1b60e0b1b60b0,0x1199393399196636,0x929a992b90900e9,0xb0e9295959292909,0x6680b1b1b0bdbaad,0xbdb2e91bdbdb1b8,0x9afba1b86680b1ba,0x1b0b1b0b60b60b1e,0xb55e96886881b2e9,0x5f89b7b9b5585ad7,0x7b7b4bb7b4559b81,0x20020e7b0e57b15f,0xb47bad224d24d200,0xb2002007b15f43b3,0xdf9b9b7b0e815f9,0xb007b7b0015f7b4c,0x84bb7b45ad7b5227,0x7b9b69b558559b86,0x27b67b0e57b67b,0x47bad224d24d2002,0x32f561df43b49f3b,0xb15f7b84f7b50f3b,0xe8861df9b2002007,0x7b015f7b09b9b7b0,0xe89b8848e8227b00,0xb440f1e804e888f2,0x2d4d2d2d442d43b3,0x47b43b442e8fb84d,0x484f89b2e83b43b4,0xae808804e844c0df,0x82e01e80801e81e2,0x6e0201e21e01e230,0xfe0661df047e01e4,0xe122a2a112b2b105,0x552200222b12b2b0,0x2002b22b0082a002,0xe2b2e20022b2b0e,0x1aa1a0b0ea10e200,0x20ba0e1a0b12ba,0x7789fa2b0025522,0xea2b1ea2b0ea2ba0,0xba112b10ba17b7b0,0xf02baca691df0a12,0x3c2ba12bb5f0ea48,0xe1a0b12b2b11a0b,0x12df0ba0e1a0b0ba,0xb5f1b551b1b661ba,0xca2b2b0ea9aa0e2b,0x6fa2b56f0ea0e2ba,0x9b115fe3fad2b2b4,0x7b11f4f235fa210b,0x2a3bf46f2bac9b80,0x1ebeb11f4f7b11bf,0x5522002e2a2a222b,0x71df221e0246f002,0x2b007b59f227b2,0xb116b7b1222bf6e2,0x8d2b209d2235fa27,0xb9b558471df2027b,0xb7b4559b844f89b7,0x7b0e57b44f7b7b4b,0xd07b225c0df7b20e,0xf43b3b4001b27b09,0xc0df5c0df2007be3,0xf2471df0807b225,0xb9b7b0e8671df9b0,0x771df5c0df5c0df9,0x5c0df7b7b00e3f7b,0xdf5c0df7b000e7b,0x7bad27b2bf21bf5c,0xb11a9a1197b5c0df,0xe2b11a01a0e1a1e2,0x2b8d882baa691df2,0xdf1e2b0eafb2b22f,0xf2b002b2baa2ba61,0xf671dfad2b2b271d,0xaa1a92b93b2ba915,0x11a01ab2baa0e2b1,0xab2bdc72b0e3b2b7,0xfb2b2d2b8d882b77,0x1eadc2b2b0e92b2b,0xb59f2b002b2b772b,0x94c0df771df2d2b2,0xb5f1e7100ea0aa9a,0x3c0571df1e24e0,0x224e0b5fb61df07,0x4fd7b4a2a3e29290,0x20027b1b1b45f27b,0x22a000e23b27002e,0x65f0e290e2a2e200,0x7b2e24bf7b58f2,0x6116611616610e2,0x22a2a122b9b82b3b,0x222b61161ebeb0e1,0x7bf1e23e02552200,0x22b7b69f22b5bf,0x890e2002b7b6bf22,0x89b818818989ab2b,0x72b73b3b7112012b,0xb2b2d2b82b88bbf7,0xb69f89b2b3b8998f,0x882b4d0e82b80082,0x27e01e7100e902e9,0x9f0700770181df1e,0x24e0181df223e07,0x11dc8c0bab1abab1,0xab0b0e2b0b2b112b,0xb6b666bab0bab0e1,0xb3b0cab774b1d1d4,0x9bf772b2babab2b2,0xdf2d2d511df8bf44,0xb47fab681df2b511,0x72b72b2b7dc2baba,0x1df2d2d5bf37f2b7,0x33b481e9b561df58,0x1b7b07f80e9b4438,0xf87b7b227b7b1b8,0xb7b08804041e0220,0xb000f20b91df7b07,0xb43b440049b08027,0x87c8427c400f3b23,0xf27b0207b07b7b9b,0xf29b1e09b9b000,0x200f829b889b200f,0x1b61b1b626617b9b,0xb28bfb81df200626,0xaa779a81df27b8d7,0x29a22002a9a93b3b,0x72200273b73b7007,0x22e0b61df099f23b,0x9f22cccc22002020,0x90901e70661df20a,0x71e030901e21e01e,0x202fe0701e21e01e,0x2ce079f2e068f01e,0x1e01e90901e722e0,0x1e01e71e010901e2,0x1e201fe0cb0701e2,0xb1b0b2d6fa200fe0,0xbfb9fab0c0b1b0b1,0xd27ba791df04bf09,0xb2d6fa20b110b7b8,0x82ab0cb1f3b0b110,0xdf46f4bfa9b82800,0x11c7b1091df2a891,0xe2a2a227b0b17b0b,0xfe91df0025522002,0xf7b291df0e2f0f37,0xf0e2007b0082a246,0x2007b02a207b391d,0x841c7b422191df6e,0x9b69b5589b7b9b86,0x7b67b57b57b67b7b,0x7b06c07b22a7f7b2,0x43bf91df3b4004c2,0xf7b20f3b51f581df,0xbe3f7b491dfa7fa7,0x807b22a7fa7f2007,0x91df9b00f2a81df0,0xe3f7b09b9b7b0e85,0x7f7b000e7ba7f7b0,0xb191df2091dfa7fa,0x91aa17ba7f7bad27,0x3c2b2b9b2ba9a93c,0xc3b711a01ababaa,0xca2ba2b3bdcab73b,0xb8d888d772b2baa8,0xab0e90c2bfb2d2df,0x2b002b72b2b7dc2b,0x91df2d2d69f291df,0xe3c0ba9a90b984f4,0xa00b2c3df0baa0b0,0xabdb0a1dfdbab13c,0xc8c8cdb47f681df,0x8d888daa48f56f0c,0x1df1eafb22f22ffb,0x91df3c003ca56f99,0x1df591dfadad6bf3,0xf77100ea0aa9a986,0x9f070e02e7cb1a1d,0xc81df1e24e0b5f9,0x100222e0b5f0090f,0xa0b0ba0e1a0b12ba,0x255220020ea0ba11,0xa2ba2b772bac00,0xbaa991dfa89faabf,0x17b7b1eacc2b00a2,0x2a1121129291ebeb,0x25522002611622ba,0x27bbbf22b3b22700,0x90e2a2e2002002a2,0x70e2002b1e22b1e2,0xa11b90ea90b97aba,0xa0ba1b0ea0b0ea0b,0xb73b7002cca22002,0xc2200200a00aaab3,0x22a00a00a99a2ccc,0xb7bb91dfad7bcccc,0x887b848898978877,0xe47b473b44708007,0xd4fb7742b48d0e81,0x4d78870809090842,0x7b3833b5b1e80084,0xf00f7b7b220e9b5b,0xf88b27b200f8514d,0x22a04df7b5857ba5,0x2a3f2e200f800f7b,0xba3f20e00f3b23b2,0xb20e00f3b23ba3f3,0xb226c0df9b8cbf89,0x2191df091df7b227,0xf200f0e22bf1bf,0xf220e89b1e29b9b2,0xf9b200f82212f200,0x29b889b21e00f200,0xb8188100f9b200f8,0x11201b04df889899,0x3bdc8d70e3b77b3b,0xf291df758f78d89b,0xd2dfb82b0e800859,0xe8dc88d0e988fb2,0x988cbf4d84d4d2b,0x68f07003e73c04e9,0x220e0181df1e2be0,0xa12ba100181df0e0,0x1a92b90ea0e1a2ba,0x255220020ea1191,0xa0a00a2b3b73b70,0x2002cc2b2200a00a,0xe87b7ba99a2cc2b2,0xb0e89b885b0e83b0,0x822887b8227b0e81,0x3b5c3b227b0e230e,0x288220efb3b23b5c,0x27b0e27b27b7b2e8,0x81e2887b2280e2fb,0x1e820e87b22fbfb2,0x827b828827b22822,0x14df2e89b8845e82,0x442c1e809e8fb886,0xb3b43b43b447b43b,0x91df89b2e83bfb43,0x40efb4fb4771df44,0xefb808800e87c2e8,0x8fb3e8fb6e8cbf81,0x22e03e21e80805e,0x47e03e21e41e0308,0x201e27e025e0a9f0,0x9eb991e023e026e0,0x918e91910e92b2e,0x81e2bdbaa2b110e9,0x93b3e9db2bdb2b1e,0xfb1e8a2ba691dfcb,0xb1e8909900e9afba,0xbe93e81e92bfb2bf,0xe908e9814df4e93c,0xedb1e82edbaadb11,0x1e8a48fa3c3b2e91,0xe8909900e9afbafb,0x909e93e81e91efb1,0x97b928b093e01e90,0xe01e41e01093e029,0xb208fe042e024421,0xe99b3e900fe02fbf,0xfb90e29922914df2,0xb22db8b1e901e299,0x3b228823bdb3bdb3,0xbf2891df3b2e92db,0x2882902902996e23,0x22822821e92fbfb2,0xc3bdb0bdb9292929,0xcac3b0b3b11db3b0,0x4df1ab0b0c1eb0ca,0x666b474df0bab138,0xc1a1df6b1d1d6b6b,0xfababdcababacac0,0xaf82fb81df3b3bb9,0xdb0a1df3b82f2af2,0xacab0c0c3b3b0c0e,0xcac0c1a1dfacabac,0x8f0df7bfe91df0c0,0x91749ff91df8f0df,0xe9a910109917393,0x9591e21e022a9191,0x2b72b770070e0225,0xaa9799727db22002,0x200900902022e0a0,0x20821e92cc2b2200,0xe92292200200208,0x9393df97970e935b,0x5b0e95b0e98993b9,0x80b5b5b0b1e5b0e9,0x2b0b5b2e91e5b866,0xb1e91e5b86680b2b,0x1e95b0b5b0b60b60,0xb99ac2b7e9688688,0x2b971f9a902b92b2,0xb6f3df99fb9fb989,0x220b992b93b5b3b5,0x299222bfb226620b,0xb99881e9fbfb0b0b,0xe9c44df0e9593df3,0xe98993b99b44df0,0xb1e3b0e9fb0e9fb,0xe91e3b86680b3b3b,0xefb86680b2b2b0b1,0xb2b0b60b60b1e91,0xe55e96886883e92b,0x660068669b660061,0xb60e0664466fbfbb,0x61e5200256fc1df7,0x56559c63b662e54d,0xb7b9c9b9b66883e6,0x4d8860e560e567bb,0x86488633b885b886,0x8686863b86ed1df8,0x4d6b9c6b9c6b1e86,0x2e8fb866b6b64d6b,0x6869c3b65c9c5c9c,0x866869c9c65c3e86,0x5686889c1e82e62e,0xdf466ae1dfbb661e,0xb660069b66866dd1,0x2e1df606e1df0669,0x666e52002563e1df,0x9c9c632f69c3b63b,0x6883e65655bbbb56,0x80e565660e59b9b6,0x5c880af5c884d84d,0x867b88607b8ed1df,0xb0e4d54d53e87b0e,0xe65c83b9c3b9c8f,0x1e86685588668655,0x1cf5c88284d28c4f,0xf7b87b0068864488,0x54d7b8820027b871,0x3b7b3b9c8fb4d57b,0x86686556881e67b8,0xf2e849e87b0e8558,0xb5858854e89b8878,0xe3b2e8fb85ebb1e3,0xbb89b2e82e3b32f1,0xd8862e85885ce81e,0x88640f3b880d8864,0x6863b860af8861cf,0xb4d6b1e3b1e86363,0xb2e8fb866b6b64d6,0xb3e866863b3b61e3,0x2e62e86686bbbb63,0xa2b01a686883b1e8,0xe1c02df12b10aa2b,0x1e52002a2b0e0aa1,0xe1a10b10b1dfa0e1,0x7baa112ea1e51ba1,0x1e1b22df12b112b5,0xa02b1b2b22b00f4f,0xe11e5221b002b22,0x11b19b151161b10b,0x1ba1b1ba5511aa2e,0x7d47b57b552a1df5,0x4f4b44b4bc22df4b,0x221b1b257b7d004,0xb0e5654b53b0e520,0x85bd1b5586551b51,0x554b4b1b1b54b9b5,0x1b51b51bd01df57b,0x1b1b2e57b552a1df,0x42b9d2b22922a009,0xdffdb42dffd5a1df,0xdf0045ff32df43a1,0xdddd220027b7b642,0x10e0b13b3b11b1b2,0x99a1b551b16610b1,0xb0b0b8d0df4a1dfa,0x6bdbd7b1b1b7b1b1,0x22661e1252df1611,0x520022b2b6001e60,0x661150b11662e11e,0xb1569b0e655664e1,0xb0b8c0b0b1e10c10,0xb0b2b0b0b770b2b0,0xb10b2b2b0b72b70,0xb0e12b0b2b0b60b6,0xb60b60b10b5e13b0,0x1df2b0b0b4b0b6b0,0xb0b0e12b2b0b0b6a,0xb779660e10b0b110,0x10b770b90b92b0b0,0x2b2b0b0e70b0b30f,0xb0b2b0b60b60b10b,0xb0b60b60b10b5e12,0xbfb4b0b0bc8f6b0,0xb1e12b3b0b0e90b,0xc0b0b0660e10b0e1,0x3d2dfab0b100b0b3,0xe0b0e00b0b710b0b,0x20020c2dfa0b0e01,0xdf50b60b6e12552,0xab110b0ba1e0b5ee,0xb000b66a0e0b11a,0xbfb0b0bff0df0b,0x70b0b4d2dfab0b70,0x8c2dfa0b0e00b0b7,0x5520020b0b20bcc2,0x60e0b2e54b0bab0b,0xfa0b0bfba0b0b60b,0x65a50baaba4bff0d,0x8669b66006a550b6,0x4665d2dfa4f66006,0x669c2df7b60e0664,0xb63b6552002266b2,0xb66bb1df6b1e6554,0x880e680e6bd66fb1,0xbf6b6b4b4b9b9b66,0x67b66b7b57b567bd,0xb0097b6b557b550e,0xb6d2dfab0b000b90,0x1022000e0b0e00e0,0xba0b2b0bdb0b101,0xb1df6b0b0b60b60e,0x2b9ba0bfbfb0b0bc,0xa110b0ba0b0baeba,0x19b9ab93b2b3b966,0xab9e1a1e2bab112b,0xbbbbbab4b8d88ab1,0x2b0e9eb2bfb4baba,0xe2b0e1aba1e1a10e,0xb0b000bbbdbf1e10,0x7000b39f0b0b12f0,0xb770b0b7d2dfab0b,0xbac2dfa0b0e00b0,0xab0bab0b3e520025,0x60b60bee0df50b55,0xbcb1dfa0b0bfb50b,0x50baabaab12fa0b0,0x559a1df560e50b0e,0xb90b93b0b0b90b9,0xb2b2b0b0b0e13b0b,0x60bab0b0b2b2b0b0,0xb0b112b0b2b0b60b,0xb60b60e0b112b0b3,0xfbfb0b0b76f6b0b0,0xb2b3b3b0b0e90b0b,0x2b110b12b10b2b12,0xb2298b0b0b00966,0xbae2dfa4f0b0b00,0x20b0b7b000b440b,0xb1b11b0b20b1b220,0xb6110e0b8110b10,0x90b0bfb1b0b0e50b,0xb7baa1df9ba0b0e,0x779661b0e0b60b1b,0x833b87789892b6b8,0x85b86b2e83b8ab77,0xb0b110b661dbdb18,0xb889984b6b6b4b86,0xb886b6b6866bab86,0x2b91e8ba1df6b886,0xdf86880ab903dfa9,0x801bbd8bd6b08ca1,0x38a03df3ea1df3b4,0x7f88f2df4ba1df5c,0xff2dfca1df0807b0,0x21bbd8bd6b280e9b,0x1b0e87c1b3b0e1b8,0xd1b1b7b1df0e1bbd,0x3b7c9b889b1b51bb,0x3b1b3b1b1b6b3b7b,0xda1df89b1bbd7cbd,0x7b1b1b6b0d0df9b8,0x9b889b1b0ebd7b1b,0xb1b9b1b89b9b1e1b,0xbab89bd9b8bd89b9,0x87a8ab8788789892,0xf11ab8813b3b1778,0x84babbb4b8ab8b1d,0xab4d0e8ab80ea899,0x988da1df4d881b88,0x82b6b89892b6b898,0x83b8903df8ab873b,0x61e3b886b86b8833,0x6b6bfb86b0b110b6,0x6b6866b3b88998fb,0x8ea1df6b883b886b,0xb0b0b90b90c10b1e,0xb70b0b3b0b0b7792,0xb60b10b2b2b0b72,0xdb0b1e12b0b2b0b6,0x6b0b60b60b10b9e1,0xb3b0b0e90b0b4b0b,0xe10b0b110b0b0e12,0x98944898933b8660,0x3b8193df7785b5b8,0xdb1db1885b86b2e8,0x4b86b0b110b665c8,0xe6b66889984b6b6b,0xb40b310b0e86b880,0xb92b0b0b90b92b0,0xb60b0b10b5b0b0b9,0x5b0b2b0b5b60b0b2,0xdfab0b3e13b0b1e1,0xb0b0e10b10b0b3a1,0xb80b0e90b0b4b0b6,0xb60e10b10b10b112,0x88633b88661b1df4,0x8863b86293df8864,0xe868686865b886fb,0xb64b3b65c4b5c4b1,0xe86684bfb4bfb4b4,0xbfbfb4b64b4b65c3,0xb61e8ba1df868684,0x8668661b1df64b64,0x868fb3e8fb884b1e,0x10b0b444df1c0b16,0x1e0b0220b0be83df,0xb21b3dfea3df0b00,0xb000b220b03c0b0,0xb0e10b0b112550e2,0x11e2f3b1df8c0b10,0x1b0e0b60e0b80b0b,0xb6b1df0ba9b0e0b,0xdf6b6a0e0b55110b,0x466544df1c1e62b1,0x60069b66866f83df,0x3df606d3df0669b6,0x2266b2663b3dffa,0x51f64b3b63b65520,0x1df6b6b20f64b4b6,0x61b66b0e655c1f4b,0x9b668866bd0e680e,0x6b6b66b6b6557b9b,0x57b550e62b1df0e6,0x3b93c9112b16b6b5,0x5e12e2b3c9b2b9b9,0x112b3e1eb2e13beb,0xbbbbb4b8d888d1ab,0xb0e10e2b0e9eb2b4,0x2bbb113b1df2b2ba,0xb90b0bbb4b1df0e1,0xf0e0b3c0b0b90b90,0xc110e0b4b3df0b3d,0xdf0b2bdb0bdb0b13,0xbeb8c0b2b2b0b6a1,0xb0b60b60e0b2b0be,0x5b1df9b2b0bfb0b6,0x63c110b0b6b61e0b,0xaa1e1644df12b16,0x212b2ba2b001ea0e,0x1df6e1ac111e5200,0xaa5b1dfa0b1df1fa,0x1a5117baa556610b,0x691e1744df16157b,0x20669b660092269,0xe11e52002162b2b6,0x611a9961e50e60bd,0xdf1c0b7560e16556,0xb9093df70b0b844,0xba0b0b0098b0b0b9,0x20020b0b3e3df000,0xb11b11b0b20b1b2,0x811d0df8b1df1b0b,0x1b550b6110e0b10b,0xb0ba9ba0b0e90b0b,0xb1df1b6a1e0b1b60,0x2b9193df944df667,0x8781b86990e802b9,0x79b82f3df8898978,0xb3b17b10e3b140e8,0xa1df118d0e89b7b3,0x89984bbbbb4b8aba,0xc2e81b884d4dab1e,0x8293df5c88a44df5,0xb87b0e867b88607b,0xb3b4b3b4b3e8fb8f,0xfb1b6550e65c8fbf,0x88bd87d686881bfb,0xe87d88ca1df86685,0xdfdb99fb88fb87d0,0x9099393df5b99b44,0x920e92b71f922902,0x9fb229827b971f22,0xdb9dbdb3b13b1992,0x551b86680b110b99,0x91b1b880b0b1e91b,0xc44dfdb978891b1e,0x1e9a00900e97799,0xc22002a92ba90090,0x9a93b1a1dba9929c,0x110b99a1b880b0b9,0x9a3e9a551b86680b,0x864488d44df5c1e8,0x27b871f7b87b0068,0x4b3b4b88200228fb,0x87b81e67b8fbfb3b,0x6681bfb7b1b65568,0x8fb87b0e87d88588,0x661e1e44df1617b8,0x90069692ba60e0,0x9e11e52002169b66,0xb0e63e1655660e16,0xe16699a2e5fb560,0x4df3db1df3b5b656,0x3df5b1b1df4b36f4,0x3df7d2627da5f649,0x9b9b626365d6263f,0xb0e521bbd6bd6b26,0xbd4bbd3b63b4b3b4,0xbbd4bbd3b1b65566,0xc0df9b89b1df89b1,0xf6bd6bdab1dfbd66,0xbd1b62a1df552b1d,0x1b68869b889b1bbd,0x56bd9b6bd860e5bd,0x9b9b1e59b65bd6bd,0x92b81181bd9b8bd8,0xb0e13b2e18818898,0x4a1dfab8d82e13b3,0xbb4b0e1813b1dfab,0x112b82b0e9884bbb,0xb1df4b80e181bb18,0x54dfabeb1df7889,0xa9a90ea00a77abab,0xc220022ba2b00900,0xaaab3b1a1a1b2ccc,0xba1b0e0ba6b1df0b,0x661aa1baa10b18a0,0xdfad7ba99aa551b1,0x54df4b7d47b7bab1,0x57b7b007b444b4b1,0x221b1b29b0df57d,0x4b1b1b3b554b5520,0x1e51b7b560e57b4b,0xbd1b551b51b0e57b,0x1b1b0e5859b58655,0x9b884f3df2e844e8,0xe3b2c1e857e8fb88,0xb2e83bfb6e3b51f1,0x4bdbf4b4b4b1df89,0xe8da1df2e84bfbfb,0x854e89b1df81e4b1,0x861e8fb3e8fb8858,0x61b8658586868868,0xb4b3b4b35851e688,0xb2e586683e1b1e53,0x51b868681e1b1e53,0xdfdb0e93e51b07fe,0x99a1e90904e9254,0x199190920e929909,0xb2b2b0bdbaa2b19,0xb2e9db2bdb2b8668,0xbafb86680b2ba0b3,0xb2b0b60b60b1e9af,0x88688919910e92b0,0x93c995f3df03fe96,0xdb2bdb2b1919918e,0xdb2b86680b2b2b0b,0xb2b2b0b3b2e9db2b,0xb60b1e91efb86680,0x9910e92b0b2b0b60,0x3df01fe968868891,0x998b22e9299b996f,0xb2b191991921e9fb,0x6680b1b1b0b3b2b3,0xb3b2e91b2b3b1b8,0xfbfb1b86680b1b1b,0xb1b0b60b60b1e91b,0x88688919910e91b0,0xb0b0b90b90e15e96,0xb0b0b3b0b0b90b93,0x60e0b2b2b0b0b2b2,0xb0b112b0b2b0b60b,0xb7a1df0b2b3b0b3,0xe0b112b12b0b2b2b,0xb0bfb0b6b0b60b60,0xb112b3b3b0b0e90,0x8662b110b0b2b60b,0xb89892b6b898943b,0x3b8944df8d1f82b6,0x1e3b886b86b88338,0xfb86b0b110b663b8,0xe6b6688998fb6b6b,0xb2b0b0e10e83b880,0xb339330b90b92b0,0xe30b0b3b0b0b3b0b,0x112b0b2b0b2b60b0,0x11df0b3b3b0b3b0b,0x1dfeb1df0b3b10b7,0xb110b0b2b0b0b5a,0x80b0e90b0bfb0b6b,0x8110b2b0b10b613b,0x2c3b8866db1df6b6,0xa44df886d44df886,0x86fb886fb8863b86,0xb3b61e3b1e863636,0x8663b83bfb1e3b63,0x681efb67d7d63b4e,0xb6fb61e8ea1df868,0xb1e866866db1df6f,0xe168683b3e8fb883,0x31915e91912b2e90,0xb86681e13b2b3b2b,0x81e13b2e13b2b3b2,0x88ce14bfbfb4b866,0xb0bdb0b0b5e16886,0xb3b0b0bdb0b0b3b0,0xbacac0b0bacac0b0,0xb8cac0b0b0ceb0b0,0x16b0b6b0b60b60e0,0xb6b0b60b60e0b4e,0x3b0b0bdbdb0b0b6b,0xbac0b0b11ac1ac3b,0xac110b0b6b60bebe,0x900e93e13190e166,0x5290909295e12b90,0x1e91e51e80bfe15e,0x171e51e91e585be1,0xe9a91e099173939,0x9591e21e022a9191,0xdb7db770070e0225,0xaa9799727db22002,0x200900902022e0a0,0x20821e92cccc2200,0x995e19292020208,0x5291e0295e19b91e,0x905051e00bfe15e,0x50909055085be109,0x81e088483830e89e,0x50e0221e0225e59b,0x540041e584e5002e,0xe05057b2e820021e,0x2024e50050080082,0x9baf90ea90b91e10,0xa2e1aa02b00ea0ba,0x1dbac1e11e520021,0x9c9fa1e52002109e,0x112a00a00e10ea0e,0xe20021e157b0e1a5,0x21e10e2929a281,0x2023e1db21e11e52,0x99221e50e10e0120,0x9f520e151011a822,0x1e088483830e855d,0x7b8229b81e5889b8,0x40e0221e01e288,0x22fb4fb4b24b5544,0x2020507b7b2e8200,0x520080087b0080e0,0x585585800d9f251b,0xe102027b828822e,0xe93e19b977991e19,0x78781e19ee1a8e15,0x8be10790797fb74b,0x1e9093e01e75e93e,0x1010010e01e21e0,0x73e01e21e01e71e,0xe01e201fe0fb1df,0xb5b16b8c1ce01001,0x5b6b5b10f6b6b5b0,0x492df776b10f0b6b,0x6b6b4b2b2b0b110b,0xc8c1e2b36b0c664b,0x410f46b5b442b2b8,0x8c2b5b6b6b0e5b6b,0x4e6bab42b2b42b6b,0xdb0bdb6b6b2b662b,0xb3bdb6bdb3b6b3b,0xebeb6bec6bec6b3b,0x6b663e6b0b110b0c,0xb0e31e6b5b0c6bac,0xbdbdb3b1e6bfc6b6,0xb6bec0e6b6d0c0c3,0x46b6bac664e6b0c6,0x3bb5bbb5bbb2e35e,0x433e43b5b3b5b32c,0x1e44f1df3b0e45e3,0x3bb31e41e31e4343,0xe51e31e3b5e33b8e,0x52e01e505052e01,0x501e54d1df0501e5,0xe01e407fe01e52e0,0x62f1e4200504e29,0x464f062f9b889b4e,0xb1e062fbb04009c0,0x7b1e050062f3e07,0xe87e01e4200504e2,0x9c00e464f062f1,0x62f883e080e0bb04,0x205e22e024e087e0,0x50e043e031e01e20,0x9c445e09c3e03ee0,0x1e00e47b441e00e4,0xe01e35e04b7b4b7b,0x57f3001e20201e21,0x34330303b3b00fe0,0x3bde00e34331e00e,0x1e2002e20522e01e,0xe06050e0bbbb0400,0x464f7b004e1df7b3,0x409c0430e43ebf3,0xb7b3b4e04b47b49c,0x7b07b4e04b003b7,0x29c9c242bb20221e,0xb4b2bb224b229c9c,0xebb9c9c47b29c24,0x9c7b2e04b5054b0,0xb9c43c5f3bb49c7b,0x20024b9c49c4b43b,0x20e07b9c450fbb4,0x227b50f50f7b20,0xb402024b9c4b7b22,0x2d49c45b9c45b9c5,0x32c2e3bb5b4b5b9c,0x4b9c40e33b5b3b5b,0x3b3b44e39c39c4b4,0xc44b49c9c1e3b49c,0x6e35c1df34c1df39,0x33e3b2e34343b43b,0xb2d4452d52e33b5e,0x644b0e2d5b2d5b46,0x5059c0405543bb46,0x5e1df50f44200265,0x9c1df446464f7b44,0xe49c447c1df64f9f,0xf44664649c649c0,0xf50fec4e44b50f45,0x46b2d1e44b44ec50,0xecf65b6becf6b5b6,0x62d6b6b2d62d446b,0xf6b13f6b60f13f6b,0x3fe1dff9f9c1df50,0x664649c649c449c4,0x9f50f4cc1df50f44,0x646465b64460e9ce,0xec1dfbc1df10f65b,0xe9c4410f50ff8f6,0x4561df450f466446,0x9c69c660f0e660f6,0x445b45b5b466b66b,0x2c2c5b9c5b9c5b2d,0x49c2e410f5becf5b,0xf10f440f10f2e49c,0xf410f2e49c460f40,0x2f9c10f5b445b432,0x40df65545b45b9c3,0x60609c6603066e54,0x656559c460e36633,0xe066553b65c6633,0x7b69c62002569c46,0x2d20560e560e5644,0x4b24242424240424,0xe47b22d244b2bb2,0x4042e09c0e430340,0x5e420024545440e0,0xb7b20027b2e42002,0x11df05002024b9c4,0x500404006e505053,0x2d1df6467b07b2e0,0x1e05056556046464,0x561e0551e07b67b6,0x25252504c052e056,0x353e02525022e025,0x406441d1df46ae0,0x7b67b62e0501e45e,0xb40d45b4d4bb49e0,0xbb1e4334bb5bb54b,0x409b9b40e80e4334,0x1e410fbb40303340,0x4bb0e47b47b0e47b,0x7b04040d21dfbb0e,0x50e04402025656bb,0x2e52e0501e30050,0x3e030e030e01e505,0x309b0e088e050e05,0xe0501e31e02e32e0,0x53e03b0e03b8e050,0x531e51e30552e01e,0xb2e0505030301e53,0x53003e3002e33b03,0x1e5005051e03031e,0x30e01e50501e51e0,0x88e050e053e040e0,0x1e01e51e0409b0e0,0x52e086e051e04884,0x66b6b6656b51e01e,0x66fe1dfbb666b6b6,0xec620024669c9c64,0xbb7c1df6436367b6,0xb65c66330e6bb6bb,0xbb2bb2bb5452e643,0x353554363004bb22,0x24640e5469c0e464,0xe43bb344bb47b200,0x2004bb7b4040430,0x20bb403b5c5c3b20,0x5b5e4c0f450e4542,0x5bbb5b42c4bb5bbb,0x431e454340454bb,0x49b4240404243454,0xebbde4bb03fe4848,0xc663635568e51e41,0x9c609c0664660039,0x367b69c62002569c,0x62e564b4b39c6436,0x660e53b65c663365,0xbb2bb220021e3565,0x3e30033b2823b6f3,0x2e0bb06d1df2e300,0x30030661df803b3b,0x1e01e203033b883b,0x22e0201e20201e2,0xf0401e81e01e41e,0xd1df01e88e087e04,0x661df08ae0bb2e07,0xb4c0f655bc0f4b56,0x65b4b62d445b45b5,0x69c5b9c5b2c2c5b,0x34b060436443634b,0x4b9b626060626446,0x444b461e49b4b868,0x40cf6bb4bb446646,0x32f410f466469c4b,0x5b9c4b64b10f2e64,0x665b6b6656b565b6,0x6366ac1df4664b6b,0x50f620020cf66bb4,0x446464ad1df647b6,0x52e64ec650f4e646,0x2d44bb2d22d2452d,0x5543534640044b22,0x20cf640e54644363,0xd1df347b450f4200,0x7b449c040430e43b,0xb5c5c3b20020044b,0x450f4ec3e404b403,0xbb4bbbb44bb2d422,0x4b2dbb9c9cbb9c9c,0xbb9cbb0e4bbb2d4b,0xb543539c49c9c49c,0xe49c4b5459c4b43b,0x4cd1df3bb49c49c2,0x9c2e44b44b43bb9c,0xc44bc0e450fbb4bb,0x4bc9cec50f50fecb,0x4ec4b9c4b9c9c4b4,0x20201e25e01e24ec,0x4bb4457f0400301e,0x6fe00e43b441e00e,0x54b1e01e3b5e03b0,0x1e3c0f4b50dc0f9c,0x4b4b0d9c2d49c40d,0xe304e31e3b34b3bb,0xe39c4b54b00e40,0x3b83b83b9b3b3303,0xc44b49c9c00fe39b,0xe3b1e343b43b1e39,0x3634665568e51e31,0xbb460bb066363006,0x36367b6bb6200256,0x36565560e5443464,0x655660e53b65c663,0x9c5b2d445b45b5b4,0x3b885b2c2c5b9c5b,0xf8448849c43b2e4,0x49c4dd1df40f3b84,0xb5b885b4883b4884,0x2425b21e83b883,0xb2822c2c29c29c22,0x420029c49c440043,0xb2e09c00e1df3b88,0x23b883b20020803,0xe20201e21e01e202,0x1e01e41e022e0201,0xe88e087e030401e8,0x8ae09c2e01e1df01,0]) KE Lh Li rfl (by decide+kernel)
def MY:=[O::E::Bo::E6,O::E::Io,[O,E,H,A,Ap,C,D,F],[O,E,H,A,C,D,F,Z],O::E::H::II,O::E::H::GU,[O,E,H,A,Aa,D,F],O::E::Bg::E6,O::E::X::E6,O::E::X::GG,O::E::IS,O::E::Aq::E6,O::E::A::AX::GG,O::E::A::BK::GG,O::E::A::Bf::GG,O::E::A::Cp::GG,O::E::A::AL::GG,O::E::A::Bh::GG,O::E::A::AF::GG,O::E::Jj,[O,E,A,Ao,C,D,F,Ah],[O,E,A,C,D,F,AH],[O,E,A,C,D,F,AC],O::E::II,[O,E,A,C,D,AM],[O,E,A,C,D,A1],O::Af::E6,O::Io,O::FV,DM::G2,0x888088808880888::G2,AA::G2,AA::HC,AA::Au::EZ,AA::FN,AA::Fq,AA::Go,AA::Fy,AA::H::Ft,AA::GV,AA::A::Ap::Hn,AA::Hi,BC::M::EX,BC::Fo,N::M::Hm,N::Km,N::M::Iw,N::M::GO,N::M::I6,N::M::Fx,N::M::J5,Kr,N::M::E::A::IK,N::M::E::A::G1,N::M::Ie,N::M::If,N::M::E::Ga,N::M::E::E9,N::AP::F0,N::HC,N::Hm,N::Ax::E::Fe,N::Ax::Fx,N::Bd::EX,N::Hh,N::At::FY,N::B9::E2,N::AJ::FY,N::E::Bo::E7,N::FN,N::Fq,N::Gj,N::IA,N::Iy,N::GM,N::Is,N::E::H::E9,N::E::Y::Fl,N::E::Kb,N::E::Jm,N::E::A::Bm::Fh,N::Ks,N::E::Hi,N::Go,Ig,N::E::A::J::IK,[N,E,A,J,D,G,F,Z],N::Gg,N::E::Kg,N::Fr,N::E::Hj,N::E::Jh,[N,E,A,C,CU,D,G,F],N::E::A::C::CU::Jc,N::E::J2,N::E::Ib,N::E::Hs,N::E::Jd,N::IB,N::E::A::Ic,N::HV,N::Kt,N::E::FW,[N,E,A,C,D,G,F,0xfffffffff300f300],N::E::A::EJ::Fh,N::E::A::FP,N::E::A::Aa::H2,N::Gd,N::Fy,N::GH,N::E3,N::Ha,0xc0c0c0ccc0ccc0c::E2,Al::I7,Al::H7,Al::IY,Al::Ku,Al::Kv,Al::E4,JQ,Al::E::F4,Al::IC,Al::Kw,0xd0c0d0c0d0c0d0c::Ks,Cf::M::F0,Cf::E::Fe,Cf::Fx,CD::E2,Am::P::GB,Am::A0::Fj,Am::Ax::Fj,Am::Hh,Am::E::Gr,Am::Gj,[Am,E,H,A,D,G,F,Z],Am::E::It,Am::E::A::AL::Fh,Am::Gg,Am::Fr,Am::GA,Am::IB,Am::HV,Am::Gd,Am::Fy,Am::Gr,Am::E3,0xf000f003f003f00::Fr,0xf000f00cfcccfcc::E2,0xf0f0000cfcf0000::E::A::AF::GG,0xf0f0f0f0c000c00::Kt,AO::M::F0,AO::Hh,AO::At::FY,AO::AJ::FY,AO::IA,AO::E::Fe,AO::Fr,AO::E::Hj,AO::Fx,AO::E::Jd,0xfff0fff0ccc0ccc::E2,Ch::BY::EX,Ch::GO,Ch::HT,Ci::HT,Ci::BH::EX,0x2030203020302030::E2,Ad::M::Iw,Ad::M::Ie,Ad::M::If,Ad::M::E::Kd,Ad::M::BH::EY,Ad::S::Fm,Ad::HC,Ad::S::F4,Ad::Ae::Fm,Ad::Ax::Fo,Ad::Ax::EZ,Ad::E::As::J4,Ad::E::H::Ka,Ad::Fq,Ad::Iy,Ad::GM,Ad::FH,Ad::Go,Ad::Fy,Ad::GH,Ad::X::EX,Ad::Gn,Ad::Y::F4,Ad::Gw,BU::Gc,P::M::Fo,P::M::GB,P::M::EX,P::S::Fo,P::S::EX,P::Kj,P::Ae::Fo,P::Ae::EX,P::A0::Fo,P::A0::EX,P::Ax::Fo,P::Ba::Fo,P::GS,P::FN,P::Fq,P::As::Fo,P::IR,P::H::Bg::EX,P::H::Hp,P::H::A::Ev::EY,P::H::A::Bv::FC,P::Fy,P::H::Ft,P::H::Ff,P::Ip,P::HE,Ir,P::H::Fa,P::H::FY,P::Gf,P::Gb,P::Hp,P::E3,P::Ff,P::EZ,P::Fa,0x2aaa2aaa2aaa2aaa::Fo,CE::M::F5,0x3000ff003000ff00::M::FQ,M::0x3030ff303030ff30::FQ,M::AS::F6,M::HC,M::U::E2,M::Hm,M::Im,M::A0::Fj,M::A9::F6,M::Au::Fj,M::Au::GO,M::Au::Fx,M::Au::HT,M::Hh,M::Ag::Iw,M::Ag::Ie,M::Ag::If,M::Ag::E::Kd,M::B9::F6,M::0x8aaa8aaa8aaa8aaa::EX,M::Gz,M::IW,M::Cn::EX,M::E::Ei::EY,M::E::H::Ke,[M,E,H,A,Ay,D,F]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P8:LevelN true KA 8 MY:=levelStep_fast (nl:=880) (nx:=Lj) (decHints KN 15272 [0x62e4654c0f4561e3,0x4e31e3b3bb366b6b,0xe34406044602fe30,0x69b4868446330303,0x3b61e31e41e361e4,0xdbb6bbb6b1e33b6,0x1c1ebb5bb5bb0dbb,0xf9f9c1df4ad1df64,0xbcd1dfbd1dfbb363,0xbb0e6bbc5febfbbb,0xbecbbec6b666b6bb,0x5c3b1c331c2e40eb,0x49cbb0505bb53b5c,0xb7b200205564bbbb,0x20051e2bb1c7becb,0xe0430e43bb3401e,0x9c09c0bb47b4bb04,0x9c003b7b7b3b3e0,0x7b07b2e05060bb0,0xb51c1ebb5bbb5b0e,0x10f50f43bb34bb5b,0x47b450f7bbb7bbb3,0x5b335b44bbbb0e7b,0xb69b8874f89b9bec,0xbb50f33633bb10fb,0xf84fec4bbbb410f,0xc50fbb0bb050fbb5,0xf44020256560ebb1,0xb2fadad4d22f4d22,0x5c50fb2f5b2f5d0f,0xfbc1df50f5c0f1df,0x4bb450f50f5cec1d,0x888d7b7b62f62fbb,0xb0e7b88664f7b68d,0xdf64f7b62f62f7b9,0xe6d0fd0f0505861,0x504e2660202505,0x402e43b1f1df442,0x2f6d1df04000e1df,0x5d1df9b889b4e06,0xe07b0062f009d0df,0xe05e507b1e050063,0xf1df441e5052e052,0xdf00501e49e00e42,0x1e7b1e04d1df03d1,0xe41e5404fe507fe0,0x1e55e43440f1e400,0x24053533e532f6e4,0x54484849b4240404,0xe51e31e45e55e43e,0x1df04e31e535302f,0x35c1df4c1df6e34c,0x300e304e54e33b8e,0xb3b83b83b9b3b330,0xe3b43b3b5e35e59,0x35e55e31e51e33b4,0x7e35c1df1e31e535,0x31e3b1e31e51e33b,0x4d5c5cad1e31e51e,0xc0f4d5adc0f4d5ad,0x4dad4d4d7b4d7bad,0x887b71f34f4d4dad,0x35c4c4f35c4c4f7b,0x4f5cc4f5c7b7bc4f,0x878f87b5c885c5cc,0x7b9b7b0e89d0df7b,0x8271f9bc4f5c4f0,0x7b58589b7b271f08,0xc4f7b3e1df2e1df0,0x87b7b887bfc1df7b,0x887b71f8871f7b1e,0x1e5c1f04fe51e87b,0xf49c33f1df3bb49c,0x7b9c9c3bb40f6c1d,0xb1b881b1e5bb9c7b,0x80821b07e57b887,0x3e507b1e89b7b21b,0x5e57b1e87b1b881b,0x22e05022e01e21e8,0x32e042e01e20202e,0x1df1e048841e01e4,0xe050e09b0089e06e,0x7b887b3e050e09b8,0x2e52e052e01e51e0,0x32e042e0401e5050,0x7e054e01e41e01e5,0xe080e09b8e030e05,0x2002425b21e01e53,0xb22c0f652c0f4b52,0x47b29c22c2c26224,0xf9c449c34b46400,0x269c449c4b46364,0x54b00567b4bb420,0xe07b07b3e04b0060,0x8684b9b6221e0221,0x64b7b62200229b4b,0x22e01e302027b4b,0x2e01e20202e22e05,0xe31e0342e32e0303,0x50e09cae09c1e01,0x1e3b3e080e09b8e,0xc0f6b5220021e31e,0xbb36226b22c0f652,0xbb7e300333b23b23,0x562e3000e3bb4e3,0x3b3e0bb006005bb0,0x9b6331e0331e03b0,0x63300339b3b8683b,0x1e203033b3b63b3b,0x1e20202e22e052e0,0xe4bb4432e052e040,0x3ae0bb1e01e41e00,0x3e080e09b8e050e0,0xb4d6b5c6b1e01e7b,0xbc0f7bc0f7b561e7,0x7b66b6b67b657b57,0x7b462e7b887b7bad,0xc615f5c5c63647b3,0x7b888f87b7b667b5,0xb6069b7b07b9b67b,0x7b887b7b667b61e7,0x6885626060626886,0x8687b86882e657b0,0xf6b522002422d26,0xf26226b22c0f652c,0x4640047b282c1f24,0x5c645c5c6364435c,0x62f00567b8842002,0x807b3e062f006005,0x868856221e0221e0,0x7b8688622002257b,0x4e4200204e20202,0xe07d1df04001e1df,0x8005062f1e87e084,0x8be5081e062f3e08,0xe81e5bb7b7b9c9e5,0x830e83840f848bb6,0xf2e89d0df2e81e53,0x81e50ae500e80871,0x22d20e508280822e,0x28fb24d24d220024,0x47b85288527b8288,0x2e820025c45c4400,0x7b07b30e838487b,0x88009b80080082e,0x8587b2e87b820020,0x22002200200250e,0x2e4d7b7b4d1e5c2e,0xcc0f850e853e8fb8,0x83846e82e5c7b7b5,0x2e87b62f7bd0f30e,0x2e808580852e864f,0x858085864f2e864f,0xcbe50e808280822e,0x440f44f1df441e52,0xf3b8840f448841e5,0x548810f48841e532,0xc22002425b21e85e,0x47b2822c2c29c29,0xb88420023b43b440,0x803b2e09c04e1df3,0x302027b887b20020,0xdbb0d4d0d4d0d1e,0xde33b883b376f3bb,0xb1e3fbfbbbbae1df,0xe33b883b1e33b883,0x60d6b440df6b0d61,0xb21f6b21f6b440df,0xfc6b6bfc6bb6bbb6,0x6b21f6b61f21f6b6,0xac1df9c1df0ebbec,0xd1df1d1df640ff9f,0xdf3b6fc63636fc62,0xe1df3bec5c65c0f1,0xc5febfbbbbee1dfd,0xd1df60ebb2f1dfbb,0x9f1f1dfec6b666b1,0xc6b666b6bbbb6ec4,0x6fc0e6fc6bbecbbe,0xdf0d66b66bbb6bb,0xbb0d1e3440df0d44,0x3e31e3b321f3bb0d,0xb1e32d1dfbbbb61f,0x1241e31e3bde31e3,0x29d1b405b25b22,0x33247bfd04f7b2e2,0x3b2e23323eb232e2,0xaf1dffd04f0e2db2,0x1b002f24223242e2,0xdd241e209d0429d4,0x1240e27b465f41e2,0x2b1e212212114221,0xe292f65f40e265f2,0xe43fd31013231412,0x21b4342df440201,0x42df65f44245b220,0x6e0df18d0df7b44a,0x331311345b1140e3,0x43bdbdb3b5b555b1,0x41b65f445b441b2e,0xb01e4c13df0e403e,0xb4240e3440403e48,0x4603df7c1e420e45,0x34434340d0df9b1e,0x33e4545441b2e40e,0x45b341b1e34430e4,0xe45b5e47c3434434,0x3533e5b1e1b1e5b2,0x51b550e31e5473df,0x352e34334e52e30e,0x1b45b1e53bbe31b3,0x31e543b43b1b2e34,0x1b1b5b3531e51e35,0xa3df0e11e31b1b5b,0x121011b141100e1b,0xb110c3dff0f11515,0x140e13ff1df1e2f7,0xf0f11516110c1b1e,0x7551b0e3470e3711,0xf541bf0f551171b4,0xdfca3df560e5ef1d,0x1b0e5450500e51f3,0xf554c2506c05525,0xf34c1f7b557c3df2,0x554b1e430e43002d,0xb545520f46641b54,0xb41b0e3445b1b1b5,0x1b440e53b5c5c3b5,0xf0e5ef1df451b544,0x20e55b551b1b5520,0x5b0e54e39e3df0e5,0x5114dfa3f1e520e5,0x302df346c0df9b1e,0xe35535b45b3435b4,0x3435b435b45b3451,0xf1df5445b445ba3f,0xa3f43b45b45b1e5e,0x5b1e51e5b3e50e34,0x30f464df13e5b2e5,0xb10c0e1764df0e1,0xc116b11d16b160e1,0x72e10cac11084dfa,0x4b0d0d4bcd33cd71,0x171175e13bdbdb3b,0xb11ff1df2b2b5566,0x64df1bb002dfac1b,0xfab0e17170e130f5,0xd5b4334174e1a84d,0x4e13bdbdb3b5b0d0,0xb11472b556717117,0xafe1333e144ab1b,0xcb73b71d74b73347,0xb5eb0b61e30b1317,0x3b3b0bcb3b0beb50,0xcb2e1bb5e1102df1,0x3b3bb6b3202df4b1,0x31413bcbcb3b33b3,0x1e10a4df3b0e1331,0xdf1df5b2e3147474,0x3b50e311102df133,0x13b5b3b2e5b0e133,0x33302df5b315b131,0x30e42c441e3433e4,0x31e42a4df3b1e42e,0xf32e42e342c5e434,0xe33b5e32c5e3202d,0x3302df35b2c2c5b1,0x2c3b5b32c31e3b1e,0x1210fe11e33b3b5b,0x8b2e2dd4e23230e2,0x22e1213b0e2ab0e2,0x664df1e1de29e19e,0x36221210fe1f84df,0x22dd0bdd6b1e230b,0x3b2b8c0b8c8c3b0b,0xe1212ab22b6e23e1,0x224b4c218c2e12d5,0x12b21d262624b24c,0xa151510101a8f02e,0x2df500553e04e1a1,0xa1e51e07e1a0a001,0x102e1523df01001e,0x50e03e1a1a151510,0x5e15cfd02df11005,0x5051e01ea1e51e0,0x105e1a8f110e0a0a,0x1e501b0e01b001fe,0xcf11a0a0602df550,0x2df0b1e52002ce14,0x20205502cf5a0b80,0x57575c23df02e50,0x7070a5a53e02525,0x7007a0a2e050550e,0x602df5005057557,0xa5a3e025520a0a4e,0x575d23df0012df05,0x51e025250602df07,0xe01e2be0556e0a5a,0x51e01e200fe01e71,0x250e054545f23df0,0x407b57b52052e025,0x622df20050e040,0x7b009d0e01b001b2,0xf5022455440047b0,0xe0df1e02020e02c,0x5525207b07b1b0e0,0x220557b57b2e020,0x4545233df0112df,0x57b522e0252502cf,0x1f4e0a22df27e07b,0xce01e41e03e2ae0a,0x333df0111e03e205,0xe0556e001fe103e1,0xdfa11e504fe0de15,0x1ba11a1a0e1a1433,0xf2b5e1a0a00ea1e5,0x20257b0a00ea502d,0xe5733df050111e50,0xe070e05e52e0501,0x5e0a0e0a0e05ae07,0x902df5be01e71e5,0x5833df9b2df3e56e,0x2e50050e01e572e,0xa2e05602df1e5707,0xb720021e5271b2a0,0xb21b2001b21e5a74,0xf5502022e5005a21,0xe042e5933dfab2d,0x403e50501e51b55,0xb20b02df2052cf54,0x7b000e0df001b01,0x221b41b1b21e57b,0x6e5003e54b44b420,0x2b02021b1b21b1b2,0x2b1a2b0077a33dfa,0xa2b0ea0a0aa2baa1,0xb7b10b10e0ba12b1,0xb005250e20202007,0x2baa0077d33df02,0x11010100a2e02b0,0x13cf00baaeb07101,0xe40200a50024e010,0xe1b21b1b24e01b01,0x2de0557e01013e01,0xb21b204fe01e4244,0xb4431b31b446c1e1,0x221e1b220e06c1b1,0xb0e1b403df1b9b1b,0x1f1b009d1b040409,0x2505201b1b001ba,0x21b41b440041b01b,0x1b7b47c421b41b1b,0xb01b21b021b1e01b,0x21e1b21e1b207b07,0xf7e10111b1b21b1b,0x50e120e100e1523d,0xa0e1433df0e150e1,0x2dfa3e52200228e1,0x5051e0de1a85f21,0x20550112df50a0a,0x21100124e11e502,0x5522002e272720e1,0xeb11211014eb42b2,0x3522312df1e21100,0xe34b4334b5450e43,0x224b4b20044b0e40,0x4b5c3b02f24b0304,0x20e40e544b44003b,0x7b1b2409d04224b4,0x4b7b444b04044bb4,0x2df20e4b444b4400,0x2b0e14b4b44b2431,0xf0e133e10c1130e1,0xe1fb0e10d0e1b63d,0x2b2e11e2b3b0e190,0x380df1502df6e16e,0xbbbbb4b380dffdfd,0x2df12ba61df1e2b4,0x12df4b2e1bb5e141,0xb1e736e2b4b0ebb5,0x1e0220e00cebeb3e,0xbaa22eb2bcceb1e2,0xb77eb7007aa92b92,0xeb7a2eb722002772,0x2021e0eb1e0ebeb7,0x220b61dfa0aca0,0xb2ba2ccebeb2b0e2,0x2020bb20612df2a2,0xe24e0ac1e7a2cc20,0xc100e70c0aca99a1,0x2b00ac223e0a1e0a,0x21b61df0a20023e0,0x1b73374241313321,0xb1b4e203042000c2,0xe1242210213b1bd,0x22424255210010e2,0x1e73e2ac3e2001b4,0xc02ba99a1e24e02b,0x223e0a1e02beb078,0xe10a20023e01012b,0x20e72714fe171175,0xbab2b7e4ee757577,0x51512101002e12b4,0xd22df117b1fb3df1,0xd223f2125e1132df,0x50e209d023f21e09,0xf2022bf4f9cf2b1e,0x22b1e51e21b2027c,0xe56cf525511246f,0xc055251b50e0454b,0x47b56c3df54c2506,0xb4e4b4acfe22df4b,0x23f221b1b20e01b1,0x522df7b1b21b09d0,0xe1b2cf505507b44f,0xf7d0e1b623f623f2,0xcf251b57de3fc12d,0x3cdc3dfa1b1b1e56,0xa54f2ba2bac3c101,0x12b156f2b802df2b,0x2b0eb17ac3c02b,0x11b1125e12bb5f2b,0x2ce11b2e1f22dfbe,0xb23f621b20b23f0b,0xb912df0b1e51b20,0xb51b21b23e50e12b,0xb6e562622e51af51,0xb6ae51b2e536c554,0x1b1e564b4b032df4,0x652cf51e4b1b664e,0xf61b6623f661b61b,0xb0e51b1e57d6b12d,0xb61b64e1b9e51af1,0x2b12b11e2b93c0e2,0xb802df2b12b12bac,0x912df0e2b0b2b0b2,0xf10b10e0b62f2b2b,0x51b61b61b62fb12d,0x2baa2e0770b0b51b,0xc2b12b12b12bac3c,0xc2b222b2baa00eba,0xb62fc12df10b10bc,0xb5f2b51b51b61b61,0x31b9b85b35b13143,0xb3b40202411ebab3,0x9b21b1210e212141,0xa4e209b01b20021b,0x1b2204f2eb121a99,0x5221b22002e20e12,0xe2001b002a1b220e,0x1b1e73e27b0e21b2,0xa99a1e23e04c01b0,0x22e01b00710170,0xa0a05022e0111ba,0x14c01103e100220e,0xe5ce05508fe011fe,0xc01b0c01b73371,0x7101701ea1e23e,0x10111ba0022e01b,0x220e0a0a050210,0xf04b04b4334b30e4,0xb2022e01e200904d,0x44b040e043b4b7b3,0xb0021e04b0047b22,0x7b07b2e02020504,0x530e5220200200e2,0x553f1b556c555b53,0xe04df0e520e51b3e,0x1e1b24b224b9b0e5,0xb21e1b24b2e54b52,0xf51b22422df221e4,0x7d1e2520e51af56c,0xb21b24e51b521bf2,0x201df0e51b0e5251,0x21b1b2552a1df0e5,0x1af6cf4b54b51b1b,0xf1b5a1f722df1b6c,0xdf5f12df52a1f5a1,0xa1f2312df224b201,0xba1f4b22a1f4ba1f,0x1df4b98f4b2a1f4,0x1e2a1f22822df222,0x5a1f0e22bf2201df,0x1fa1f2a1f2a1f20e,0xb1fb3df1a1fa1f2a,0x11b2b12b0e151181,0x1df2baa412df2b6e,0xb1b55110f4f02b27,0x55f12df51b1b2021,0x13411c2e11e50202,0x2b1e1eb1eb3e15b1,0xeb02b59f2b772b1,0x4bfd2b2eb2bbbb11,0x1525202024bbb98f,0x24dfa2b0b0b1e2b1,0xb2b1d2b7b662baac,0xaa2e2ba12b1a99af,0xa12df0ba10b1a10b,0x5a220022b0ea0baa,0x7b2b7b10a11b2a0e,0xb7b1ea2bad2bad2b,0xdfa2bdb2bdb2b2b7,0xb7b2ba922dfaaa12,0x9a9aaad2bad2b7b2,0xbab2b7b2b7b2b6ea,0xea1aa12eaabaaab2,0x3ea5a550ea20ea2a,0xb0b72b2b75ea3e7b,0x9a22bcc220023e00,0x10b10e2b12b1a9,0x2b2b3cf0b000b0b,0x212b2b1255220020,0x2f222df2b2bcc2b2,0x12b002bac2b3c006,0x4c555b0e54b0e500,0x520e51b0e531b2e5,0xb331df0e5324df0e,0xb221b1b21e54b224,0xd22522e51e4b21e1,0x471df27d1e21b229,0xb28e51b6e59d2552,0xb71b1b21b1b21b21,0x220023e03c2b72b2,0xb12b1a2b2ba22bcc,0xe2b0012b12b002b2,0xb221012b2b571df0,0x2b2b125522002cc2,0xac2b03c62f322df1,0x1b1e7571df2b02b,0xea1e21e0301b004c,0xe07cf1b071011e71,0xa1e23e01019d01b5,0x200a0a050210011e,0xdf54b54b500422df,0x588551b51b0e56c3,0x7b57b3e5324df1b5,0x40e4b44b4b1b1b9b,0xdf57b55512df7d4b,0xf07d671df7d1b9e0,0xe5f12df1b51b5044,0x21b21b21b1b1e502,0x2c44b0e34b455020,0x5b5b4b4b5b441c4b,0x4b9b31f5b4b0e34b,0x34b54b59b9b4b0e8,0xe4b7b10fbb4b3353,0xb444b7b4b7b44b40,0xb07d771df7d7c7c4,0x52e4b98ffd0e4b0b,0xb24b24b4bbb4b54b,0xe0c12df3e402024,0xf9b889b2022e01e2,0x4b0422c1f0322d,0x21e0c12df612df04,0xf00200e21e07b0e0,0x2000e202500222d,0xa2b72b2b707b1e,0xe92ba22bcc22002,0xea191992b1a10ea,0xaa002ba12b1a2b77,0xcc2b221a1a10ea00,0x7b7ba12b11ea2baa,0xb7005250e2020200,0x1b2200200a1b71b3,0xb1a10ea0e91ba21b,0x1eb1aab0ea191991,0x1b220a0a00a001ba,0x21b1b1a11b11ea0e,0x2b005252a1b0200e,0x2f2b8d882baa3c2e,0x3ca2b0e92bafb2b2,0x13c3c2b1910901a1,0x48f0e2baa2b2b12b,0x2b9cf2b01012b12b,0x522df1010e2bad2b,0x54f2b5252020262f,0x1b28b01b5e01b1e4,0x1010e0101a99a21b,0xe01b4101524df01b,0x21b1b5e01010e1ba,0xc1b5b1b3b5b02500,0xb9b21b1b22880e24,0x9019b19b9b1b0e91,0xb11b2b9b9b1b1910,0xf3bf2b1b221b2b12,0xf2b0e1b22035f08c,0x19d3f0df0e1b3f0d,0x1b1b0101220e1b10,0x1b5b1b2b5b225252,0x1b21b1b22880e24c,0xb1911df2b1b0e91b,0xdcf0df1b19109011,0x8cf1b221b2b12b19,0xdf0e1b220cf0df0,0x221b1b11b1019dcf,0xe12252521b1b0101,0xe00afe102e101103,0xdf54e051e03e100f,0x7cf01e71e56e0722,0x1ea1e21e0309d00,0xe0100fe01e71e29e,0x822df24e051e010,0x530500501e51e26e,0xe03e25e02e52e01e,0xa1f1e0203fe01e41,0x130e11e03e2057e0,0xf0e133e10c112b0e,0x90e1fb0e10d0e1a0,0xb1e12b11e2b3b0e1,0x80df1c02df6e15e2,0xbbbb4b380dffdfd3,0xb5e1b22df11e2b4b,0xb0ebbc22df4b2e1b,0x4df11eb1eb15e2b4,0xac16b11d16b16188,0xd5cf1d02df0e1ac1,0xb4bbbbb4bcdfdfdc,0x1d02df4e12bacac2,0xb1d1d4b6b666b4cf,0x11d22df2bacac2b4,0xe130c11bbe22dfbb,0xb60b14cf01fe1eb2,0xbac0b4b0b6b0b60,0xb2b2eeb66eb1e12b,0xbb5e1f22df12bebe,0x6bb6b6032df4b2e1,0x112b4b1d2b66b62b,0x133e1eb0e130e10c,0xe1bb0e10d0e1fc0e,0xd15cf8e13b0e1db0,0xb4bbbbb4bcdfdfdc,0x2b5eeb1e12bacac2,0xb5e1132df12bebeb,0xb4b0ebbacf4b2e1b,0x12b4bbb2b2bacac2,0x30e15b0e133e10c1,0xe120e11b0e120e1,0xb2eb122e13b0e1db,0x2e1eb12ac22b6e2e,0xb21b1b26e11b5e12,0x221b221b22bebeb2,0x1b11b1b21b21b21b,0xb10e20e9b11b31b3,0xe219b19b228b1b11,0xb09b19b2251b51b1,0x21e1b3b223b19b99,0xb1e9b21b1b229b9b,0xb29b5e21b21b21b1,0x21b1b0e29b9b0e29,0x29b229b229b21e9b,0x10e211e29b29b29b,0x20206e2002212100,0x22022020e0204c0e,0xe20020b41b0b2020,0x2e20027b4d32df42,0x20220221b0b1b0b,0x332112112332e202,0x13110221120e321,0xfd24002db2a1e210,0x4fd47b2e200241b4,0xf2e2e32df7b40204,0x2119d1120300e204,0x3131130b0b133133,0x3bdbdb3b5b555b13,0x24492f00fd1b1b,0x7bfd92f7b2dddd22,0x4f5b5b0b0b1b41b4,0x32332112fdfd92f0,0x10221120e320e123,0x2db2a1e2100131,0x209d04292f41b424,0x7b440027b465f44e,0x421102265f3e292f,0xb0b1330e12eb49d2,0xb5b555b133131130,0xfd44000e43bdbdb3,0x7b465f4245b22002,0xeb211e40b0b441b4,0x20e1002e21120e01,0x2d6f2a255210010e,0xcf4e42dfc42dffd4,0x2df2292ffdc32dfb,0x209d023f20021be3,0x207b45f942df7b4e,0x4bf2301df7e201b2,0xb12af1df2192f4e2,0xb1220b2211b11220,0xb275f2301df7e211,0xdf92fd42df042df0,0x6620b1b1b0b0bb32,0xf142df92f21d1d22,0xb23f62e2301df92,0x42df0b20b6b224c2,0xe20b622301df0b2,0xb0b1b0b24c0b4c1b,0x1d2626224c224c21,0xb5b116d0e36d11d2,0x2111b1100e431135,0xb3b5b555b133121b,0xd1b41b46d6d3bdbd,0xdf1b1bfd92f2e1bf,0x1b01b0542df1b442,0x20021b04f445b5b2,0xe1b04f1b7b21b1b2,0x5b5b1165f0e3fd10,0x5b0d0d5b13313113,0xfd3322b2b65fa99a,0x7b47b47b7b22b233,0x5b5bd32df142df0e,0x4f0fd065f58f04f,0xfd1bfd1b65f4a1df,0xb144dd2dd20202fd,0x188181181b1b13b3,0x9b9b7ba99a1b551b,0xd41b429b2111b110,0x42df1b742df1e1bf,0x3e1b7b1b21b01b08,0x371bbd1b21b20202,0xc01b0c01b2e073,0xe7101701ea1e23e,0x1101ba0023e01b00,0xe0a0a050210010e0,0xe106e101100aa220,0x10e0a3e0556e003f,0x1126e11e504fe0de,0xde1338e155e10110,0x1020205053e02002,0xf5330e23b223e50e,0x1e5030330330f42d,0xe50e06c51e0555e3,0x30030303320e51b0,0x39b0e580e58b35,0x50052e300331b8e3,0x3b1b0030e020200,0x42df35351b1e503b,0x235353b1e50e300f,0x12303031b1b21b1b,0xe02210102213e31,0x50e2131e010e3131,0x232290e2a0e252,0xb6e30033df1df3e3,0x20202022e020233,0x302331e3b1e23003,0x1143e11e20303303,0xdf6e12d1160f2e17,0xb664646605fe1552,0xb6052df65b4b66b5,0xbf42b49c44b46642,0x2b660f6b660f4b45,0x14612b4b9c2b66b6,0x1552df16160b1176,0x2b6ac6255220022e,0x1663b64b6333e161,0xe1012211002e1771,0xb4eb42b255220025,0x1e20011eb0e1011e,0x3230e0221e0225e3,0x3e3003a0e298e2,0x202022e0220226e3,0xb3e2030e02302202,0x203030330333b883,0xe1bb1c3e1742e11e,0x6161eb0e1eb0e163,0x1eb1eb1eb1eb1eb1,0x25e13b3b4b4b331e,0xc2baceb2b2552200,0x62b5c6101667bbb1,0x41101266a2f2b9b6,0xeb11eb4e1bb1c117,0x5b5b33112b12b3e1,0x69f2b2b6eb636f2b,0x2bb1c22b0eb00e2b,0xfaa7b7b115252020,0xf610166adadd0fa2,0xeb12b2b052df652d,0x2b64d4d882b2beb1,0xf7c0df0e2b67c0df,0x202d0fd0f01016b,0x1102e105e1665252,0xfe138e13b2e12113,0xe03020202021e003,0x330333b63b63e231,0x2b62b62b1e203030,0xb62b0b0b6680e6a6,0xb2b62b3131699a62,0x22002662b619b162,0xb60b10212260e56,0x200272620e682b66,0x2b631316294e22e0,0x20020e0202010164,0x200b00e216812552,0x1e2db1e22b6861e,0x2001e298e20e021e,0x2b8842e2002645c6,0x20202022e012012,0x20222b6864e21e02,0x2722b2e2020202,0x2121a822995e2002,0x231312b8a8212199,0xe62208021212002,0x250e202020022161,0x2b88d0faa2e2b005,0x860e968fb2b4d2b8,0x13c861910901813c,0xb010182b2bd0f313,0x67c0df862b4d0e82,0x5202020e81012828,0xf0e130e130e16652,0x32e1744df0e1e44d,0xe190e1fb0e10d0e1,0xf2e17e31e11e33b0,0xbbbb4b1e31e1252d,0x1bb133e13b883b4b,0x3b883b7e31e13b2e,0x161616161694df61,0x62e1616161610b0e,0xb65c64b66b663361,0x611fc61611664e13,0x4dffc0e616161616,0x1616fc1964df6186,0x616fc1fc61fcfc66,0x6bfc66363663e161,0xac6652df3b6fc6b6,0xe1eb452df352df3b,0xc6bbbbb6b6b666b0,0x6beb666bac7bf6da,0x6bebacebacebbbeb,0x6b66b66b6fc6b6fc,0xe1794df0e1bb6bbb,0x32e130e130e161f0,0x13b0e1bb0e10d0e1,0xb1e31e1fc4e13b0e,0x1e1311e3b4bbbbb4,0x13b2e1bb133e19e3,0x272621e3b7e31e,0x66294e20b0e24e02,0xe22e020265c645c,0x21b6861e2d4f00b0,0xa361a22680e20b0e,0x61696a61212aa163,0x8b2a0e2060622a61,0x16980210e255aa56,0xb2266262b2b6a22a,0xaa2a6aa8ab8a22ba,0x262b22662282a6e2,0x626227b227b2a686,0xd2ea1dfb1dfba282,0x67b7b0bfb6b0b5aa,0xbaabaa0b5ea7b7b6,0x7bab0b0eab0ba0b5,0x2aa0b0eaabaa7b66,0xa66a0b1ea0b20baa,0xa0b7b620bfba0b2e,0xb60baa20b0ea0b26,0xe46a60ea0baa0b60,0x1b929921b1b27e01,0xb995e0410144d4f0,0x95001b1b98e01011,0x6e003fe106e10110,0x4fe0de10e093e055,0xb2b3eb1e732b1e50,0x1e0220e00ceb1e0e,0x9aa22eb2bcceb1e2,0x772b77eb7007aa1e,0xeb797a2eb722002,0xf90aca02023e02b0,0xebeb2b0e20022079,0x20852df2a1e9a2cc,0xe01e7a29202020bb,0xe70c0ac1e91e27,0xe0ac99223e090e01,0x7e01e779f0920029,0xb00e78c02b1e91e2,0x12b99223e090e0e,0xb02b00920026e01,0xe1012b02b0eb17db,0x28e155e101101126,0x205053e02002de1,0x250e29223e50e102,0x5020250550952df5,0xe00b002b72b2b71e,0xb99a22bcc220023,0x2b0e01010e2b12b1,0x20020e02b181df2b,0x99cc2b2219912552,0x2bac2b062fa52df,0x5453530e5181df0e,0x51b0e50e06c51e05,0x8b2550030505520e,0x2e540049b0e580e5,0x4200221b41b1b24b,0xe02020050054b88,0xe50807b1b000f0df,0xe500952df20e51b1,0x21b1b21b821e584,0x22e01e23e01e402,0x244c1f0a52df1e82,0xe0852df04004b042,0x200e21e080e020,0xe2023e0a52df88,0x322321122081e020,0x1210e0221e022123,0x25250e2121e01232,0x5c42000e290e2a0e,0x27b8842e20025c4,0x202202202022e02,0x2200e27b887b2e20,0x83df1011e2020220,0x521df26e0101e1b,0xe09e19e008fe1a6e,0x504df22e07001e27,0xa0e0a8e0ff3df00,0xe7e0f771e21e07,0xe23e01e2de01e71e,0xe073e0a0ba0b1e01,0xe02c27e0804dfbb2,0x70d771e070a0e0a0,0x4fe01e71e21e00e,0x52df200a0ba0b1e2,0xf9c2e07001e26e0f,0x1e0504df27e0404d,0x1e012fa1e0634dfa,0x1e71e21e00e79c77,0xa0ba0b1e204fe0,0xf7111e26e0262df2,0x123e102e1011b83d,0xe71e21e09e13ba8e,0x1e27e09e19e01e11,0x100c2e010e03010,0xe08b21e0551e012e,0x21e01e71e0a0e090,0xa0b1e202fe01e71e,0xf5e10111e27e0a0b,0xf26e03e10de13c2d,0xe1462df115e0bf0d,0xe01ea1e21e00e1aa,0x73e00f2df1e01e27,0x4b0023e07ee054e0,0xe00e74b771e2a8e0,0x1e23e01e20e7a771,0xe043e035e01ea1e0,0x4b3e03de023e050,0x41e03e20e44b44de,0x4b1e0201e20e47b4,0x73e055e03e20201e,0xf9c3e0703fe050e0,0x79c771e023e0bf0d,0xe00e7a771e21e00e,0x362df2001ea1e21,0x1006fe175e11e26e,0x1e21e03e11e028e0,0x11e27e09e10e7a77,0xbcf2df070e016c00,0xf011007010023e01,0xe072f1010e06d0d,0x373662df3a0a0202,0x2200221e07a772f,0xe047e020e0562df2,0x20e0103df0e01b3,0x1e0703df7b1e020e,0xe62dfbe00d0df9b,0x44862df34039e020,0xf03447b3430e2323,0x3b1e22e025e0562d,0x1310e313e23b7b7b,0x1e75b72e376b70e3,0xe13372f117333b3b,0x5b75b737972df370,0x62df37772f3b73b7,0x3b3b3775b0e37337,0x5b0e3862df5b33b3,0x21b053df2bc22121,0x2f11212e012eb12e,0xb62df1ca2b7f4e27,0x7fbc72f1cbcc62df,0x2e207b0df0200bcb,0xb7f22a62df2e272f,0x101ebeb1673df712,0x1011a77ce10ca0e,0x10a000e11ea1e21e,0x26e0773df31e021,0x22e34330303b3bbe,0xfe00e340e32e00e3,0x201e3b1e0201e200,0xd3df22bc21e03e20,0x2eb10e21b5a3df27,0x2dff62df1c21210c,0xbc43fbc05f1cbc07,0xdf00a243f4e22e0,0xda3df0406e2007b,0x3172df30021e01b0,0x1247b405f210134,0x2e01101e22e01001,0x40e0220e02020202,0x50e0904df6b3df0,0x8c3df7b3e020206,0xe43272df34c1f7b0,0x7b2244b0404b0430,0xb2022e01e20e04b4,0x20e04b003b7b7b3,0x62df0e07b0df1e02,0x200200e207b07b5,0xfe12118d3df2e122,0xfae122e1372df01,0x20e07b0df220e1f,0xff0f2b5e207b0df,0x20d62dfae20e12bf,0xf1e4b41e20202202,0x4b204b5054b09d3d,0x4b4b04b4b2e024b0,0x34b4b43472df34b4,0x44b4b24b4b44b4b4,0x4b420f4b4200224b,0xdf0224b4b20e04b,0xf20f7ba62df207b,0x2df24b221e4b27b2,0xc4b21e4b224b00d6,0x2024b4b24b4b29,0xc0b01011b1b01017,0x2022e00b01b0e06,0x11d0dfa007e3dfa0,0xf070031713b90df3,0xe010e01172f7a772,0x3e072f1ea1e20110,0x200e62df20220e02,0x200e200e203305b2,0xdf4b2250414df50e,0xf0e200e200e20304,0xdf9b0e20214dfa3,0x430e23220e30226c,0xf3430e23235b44b3,0x4b2200200235b4a3,0x2020220220d62df,0x23b4b4b3bde21e02,0x2e10c1eb1ebeb13e,0xdf0c116b11d16b16,0x6d173e10cac11184,0xdb3b4b0d0d4b6d33,0xdf462df176e13bdb,0xbb4b662df1c1c172,0xc112b0c0c2b4bbb,0xebf272df2d116d0c,0x2df06fe10c11eb11,0x31c072dff62df146,0xb4bc62dfb62df31c,0xb2b4b4b0dbb0dbb4,0x3e13b2bdb0cdb0c3,0xebbbeb4beb1ceb1c,0x2df12b0cac0ceb2b,0xf4b2e1e11df5e137,0xc2b4bc5fbbbb472d,0x3112b4bbb2b2b0c1,0x6e1cb3b01fe13113,0x3b4b2d2d4b6d336d,0x3672df45e13b1ecb,0xd9c74b4b762df71e,0x70ecb73b3b4b79c2,0xf2d3772df4b9e13b,0xbcb3b33b33b34c1d,0x1cb3b01fe13113bc,0x4b962df33572df1e,0xe13bcbcb3b4b9c9c,0x5c1df9c3872df4b9,0x33bcbcb3b33b33b3,0x3b1e45b0e346b42e,0xb3731134115b333b,0x4405f45b45b45b45,0xb3745b72e3672df3,0xc42c2c42e33b33b3,0xb2c42c5b432c34b2,0x1e3b42c3b3b43e35,0x772df34b44b44b4b,0x342c45b2e3872df3,0x34343b43b862df2e,0x3b1e34b35b2c2c5b,0x2c333b8e32c1e33e,0x1e33b3b5b2c3b5b3,0xbb72df11fe130c11,0x2df4ae0df4ae0df5,0xf9c11f9c5b4b5ba7,0x2b1e8c2b2b5b4b11,0xae0dfabc72df3e17,0x8cab2b4b9cab4bab,0xd72df4b9e12b8cab,0xc8c2b4b6c1df9c9c,0xb2e12b4b9c2b2b8,0x3f6b7767678e130f,0xe12b7ab773f4b771,0xb4b0b6b0b60b60b0,0x10b10b3e12b0bab0,0x716610b10b10b10b,0x171711711ccf0e71,0xe74e177177171717,0xe15e713f2d0e742,0xb6b0b6b0b60b60b,0x46446449e7ab0bab,0x14fe11d6b1d6b646,0x11f1e740e740e717,0x7ab0e72c5b1e713f,0x49e19e72e1712b0e,0xb4b1d2b646464464,0xdf6b4e736b771712,0xb7470b11712e7ca2,0x40e76b2b7ab74b76,0x6bab6b5b6b6b5b1e,0xb4476b61e76b77ab,0x6b0e4282df6b46b6,0xf71710efe710e717,0x75b0e75b0e747760,0x5b747e72b0e7ab0e,0x6bab6b1e5b1e45e7,0x5b6e4382df5b44ab,0x2621b1c21611e5b4,0x416b61fb0dff43df,0x45bbcbc6a82df617,0x82df6b161682dfbc,0xdf6b6bcbca53df6a,0x61771466782df982,0x66b64b0e0b116177,0xb60b6672f666b62b,0xf65b66b660f60b65,0xb66b0e64b7f6c82d,0xdf6b666b60b03f60,0xb165b6146b0e6882,0x65b64645b61e45b5,0xb45b5b45b45b45b4,0x16167616747610e5,0xb60e5b61e5b660f6,0x2b65b5bfa2df60e5,0xb460f665b4672f46,0x5b648bf4b7f45b45,0x72f65b65b6660f66,0x5b6b82df0e5b72f6,0x65b5b60f65b5b65b,0x30b1873df0b11e5b,0x6b0b60b60b7177e1,0x17112b0b0c0b4b0b,0xb4b0b6b0b60b60b,0xb110b70e12b0b0c,0x8fe1973df0c1166,0xb5b640b465b0b17,0x5b4b11f0b11f6b5b,0x2b2b0c0b0cac2b0b,0x72b71d74b76741e1,0x6b6d82df4b9e17ab,0x1d2b66b62b67c1df,0xa2e1013eb1712b4b,0x4b767471702fe10c,0xe417117ab72b71d7,0xbabab2b5bbbbb5b1,0xb161442d11470e12,0x1e45b0b40e10113e,0x4a2df70e40b45b6b,0x6b44b3e1e82df447,0x5b1e4171146b42b4,0xe12b6b0c2b5b6b6b,0x21b1c1c446b11470,0xb0b10c1d7f4a3df,0x492f4bcbc0b292df,0x40e100e11c0e15b4,0xf1121512101211c1,0x11e2f7b111c3dff0,0xe10b18a2df892df,0x141610b1bc140e14,0x711f0f1f0f16b11d,0xc475b5bbc1e47474,0xf82df4b42d2d117b,0x4b04055431c46644,0x442002244b265504,0x4c1f7b449c3df20f,0xf649a2df992df446,0xb644b0e44b44d82d,0xf446644b44b4644,0x4b4b5b0e44b20f42,0xfec5b4682df2e45b,0x44b444b44ec20f20,0x44b44f82df40e4b4,0xb64df0b792df4b4b,0xbcbc654df0b292df,0xb40b0b092df192df,0xb40b0bb32dfbcf0,0x2a2df0b4b0b6b0b6,0xf60e0b05f0b2b0b,0x5b0b6b0b5b60b0b6,0xe0b443f0b392df0b,0x1e430e5b660b6b61,0xb45b446640b45b0b,0xc32df1e5b45b5b45,0xb0e5b0b5b5b6440b,0xb2df5b5b0b0e5b0,0xb05f40b2b5b5b0b,0xbf443f45b45b4664,0x5b0b5b0b60b60b49,0xb65b5b05f0b05f0b,0xc11e5b65b65b65b5,0x54dfab2e171710c0,0x1f11f5b1e4173e18,0x174e12babab2b5b1,0xab72b71d74b76747,0x36b0e42d11470e17,0xb1415b40b2e4141,0x46b2e47746b14144,0xa2df6b5b6b6b5b5b,0xb40e140b66ab6b6,0x746b42b46b44b774,0xb6b0e46b766776b4,0x160e1894df6b1446,0x440b0e45b40b3e16,0xb5b46b2e4175b46b,0x42b6b8c2b5b6b6b5,0x17cf1df444a2df47,0x2b46b44b3e10e70e,0x1142b446b11446b4,0x8c11854df5e13b0c,0x12b2b1e8c2b2bee1,0x82df1e45b092df17,0x1f2d11f2d5b4b5b7,0x178cab8c72b5b4b1,0x2e172d74b747473e,0x2d2b8c8c48c42b8c,0xe1592df18c4b2b8c,0x9f2d4692df4b12d5,0x62e10c0e1eb0e14e,0x4df0c116b11d16b1,0xdf7170e10cac1128,0xbbbb4ba82df44292,0xe178e12b0c0c2b4b,0xb4b1d1d4b6b666b1,0x2d11892df2b0c0c2,0xe13eb19c1df992df,0xe1b84dfab0e17170,0x2b5bbbbb5b1e4175,0x6741e173e12babab,0x1147ab72b71d74b7,0xdf0b1e130b1442d,0xf0b0b5b0b0b9e1fe,0xb10b70b740b0b60,0xb0b5b60b0b60f60b,0x2b0bba2df0b5b0b6,0xf0bbcf5a2df0b70b,0xb0e10b0b2e17b32d,0xb3a2df0b4b0b6b0,0xb10b10b0e10b112b,0xf66a92df4b610b10,0x11174df8a2df892d,0xb03f103fbc14114,0xdff0f16b11d14161,0xb0e1592dff0f1e92,0xb70b40b0e60f0b0,0x5b0b03f640b460f6,0xbd92df0b5b6b0b6b,0x70b0e03f740bf0f0,0x7f4f0f41d46b4664,0xb2d0b2d6b0b0e143,0x60f6bf0f0b03f0b6,0xf660f6b6b92df03f,0x1d6b1d6b66b66b60,0x3774df9a2df992df,0x4b4644b644b444b4,0xf446644b73f473f,0xb692df20f41a2df2,0xf673f6b5b64460e4,0xf460f65b65b4b73,0xb82df5b882df6466,0xf6da2df0a2df10f6,0x460e4b4410f20ff6,0x4660f6440e73f44b,0x64581df420f282df,0x92df64b73f673f4b,0xf660f66b92df60fa,0x60f13f6b4b64b660,0x73f20f4b73f73f4b,0xafe130c1166b66b,0xb5b640b465b0b17,0x5b4b11f0b11f6b5b,0x2b2b8c0b8c8c2b0b,0x2b71d74b767473e1,0x12d5e1c92df17ab7,0xc1df6b6f92df4b2e,0x2b4b1d2b66b62b6a,0xc18c8c2b2bdb0c0c,0x92dfabab2b2b8c10,0xfc6fc82dfc7fc7f3,0x2b0bc6fbb0dfbb0d,0xbab1e2b09f8c0b8c,0x7171681df8cab2b2,0xfbb0df052dfd92df,0xa2df1710e0bbb0d,0xb1d4b66b66bbc1df,0x11e73b0c70b0b1d4,0xe72ba64df771717,0xb2babab2b1e2d1e4,0x41e72b772b772b72,0x6770e41710b2d2d4,0x284df117ab1d774b,0xfe1b84df0e1e94df,0x5b192df171e18c01,0x2d5b4b5b982df1e4,0x2b2b5b4b11f2d11f,0x747473e12b2b1e8c,0x2b7ab72b2b72d74b,0x4b2e12d5e1e92df1,0x2b4cc1df2d41a2df,0xdf112b4b2d2b48c4,0xdf1482df08fe1884,0x2b4b2d2d4b1e4582,0xe1419e71712babab,0xb4bab2b7e42e12d5,0x74742e7441744172,0x5b3e474474747474,0xb0e45b40e7441414,0x470e45b0e45b0e45,0x447475b4770e40e7,0xb05f6b1e5b1e4747,0xe131e11e5b7e4ab6,0xfc0e138e10c110c2,0xdb1e1e0f0e10d0e1,0xfe13b3b1e1e94df,0xb72b7bb74b747470,0x5beb1e45b1c5e17a,0xeb11fbb11feb5b4b,0x2b0cac0ceb2b2b5b,0x2e12d5e18a2df12b,0x2b4f9fbb49a2df4b,0x35e12b4bbb2b40c4,0xdf5b745b0b08fe13,0x6641e160f170bc32,0x414b1f42b45b45b4,0xb0e5b0b0e5b0b1e1,0x2b5b5b0bb1f5b5b0,0xe5b5e15b0e141e1,0x65b5b65b5b6aa2df,0x42c42c2e41e5b65b,0x2c2c2e45b2c42c5b,0xc45b44b460f2c2c4,0xf382df4460f0e42,0x5b5b2c2c5b451f41,0xb10f5b60f44aa2df,0xc5b40f2c5b4b51f4,0xb45b45b2c2c5b2c2,0xc2b8c2e2bab2bab2,0xb8c2b2b8c2b8c2b8,0xc12b0c0c12b8c2b2,0xab6a2dfab2b2b0e8,0xbbb0dfabc6fabc7f,0x8c2b47fabab8c2ba,0xbba2df72b12b7ab1,0xbb0df2bc6f2bc7f2,0xb6a1df2b2b8c2b2b,0x6f12b7ab12b8c8c2,0xdfbb0dfc7fda2dfc,0xdf2b8c8c2bc7fec1,0x5b341df4c7f5bea2,0xbc6f2b8c8c2b4c7f,0xdf5bc6f11fbb0df5,0x1e109f8c8c11fbb0,0xb4622120efe130c,0xb22dd0bdd6b1e24,0xe12b2b8c0b8c8c2b,0xd5e1212ab22b6e23,0x626224c224c22e12,0x2df6e030e02b21d2,0xe05c2df4c2df00fc,0x2e040e04ae0f1f20,0x1e07b2df21e04c4c,0x407b0e07b0e08b2,0xb3e01e43e264461e,0xb61b61e22e021e01,0x5020c0f020e03e21,0xe20201e21e01e200,0xe04c2e040e040e01,0xe07b0e08b2e0c0f2,0x41e064461e0407b0,0x1b61b69e01b3e01e,0x2e040e040e0553e0,0x27b0e07b8e0311df,0x1e23e025521e01e,0xe01e41e065561e04,0x9e11e056569e053,0xf2df51e0559e01,0xfe1ae09e1a0e0a0e,0x2e08b0e01e57e00a,0xe06c2e040e032e03,0xe08b21e0803df21,0xf4c2dfbe09b0e07b,0xe41e045e02005c2d,0x21e01b3e01e43e21,0xe21b7b1b7b1e22e0,0x553e0523df107e13,0xee1a0a0c23df500,0xf105e11ea1e52e01,0xa0a05051e02e1a8,0xe1001a1a15151010,0x33df59e02e100702,0xe0a0e0d23df21e07,0x22e0a8f02e1771a0,0x51010101011ea255,0x1525204fe0717121,0x8f0e8f01b01a8f9e,0x9b2df5502e501b0e,0xa33dfa2b0833df5,0x2002a8f9e12bae6f,0xfe1ae7fbb2dfa1e5,0x2020550ab2df50a,0x501df6b7675e11e5,0x220022e1ccf70b77,0x1710b1a0bab0b255,0xbe7177e166ab0b1e,0x446440afe19e79e1,0xe102b4b1d2b64646,0xaf0df57674e17172,0x171100e17112b775,0xb151210120e100e,0x662b0b3e10b110b1,0xf0b70702c0b7070,0x72e52c0e7e0f0e7e,0x7755ab7ab767670b,0x7720b4b24b70b0e0,0x750e7a0b4b0b2002,0x660304b0b6657575,0xc460e3663360602c,0xb66a63df4b1e6552,0x5c66336381f662c5,0x664b460e066553b6,0x44b64b62002264b2,0x64b4545644b54564,0x70704b4b554b0e64,0xd0e70d0b70709c0b,0x7af0df57559c0e70,0x755ab7ab72c57676,0x52002579c70b0e07,0x70e50e7a0bab0b1e,0x55cb2df5650b0e5,0x29e00c2e030e070e,0x91e0b6f21e0eb0df,0xe72e03ba1e0173df,0xeb3e01e71e21e02,0x1e27e01ea1e200fe,0x2d72040e0705e171,0x2e1707072709f0df,0xde1eb2dfee1fb2df,0xababa2cccc22002a,0xa2cc20202042042a,0xb774b727707700e7,0xe0ab7077040e0704,0x7200275757727720,0x2e720021e727721e,0x4b24200424b24b2a,0x202a4b4ba2002a2,0x4204b0e4303400e4,0xe04040040040420,0x4022444b42454544,0x20022444b426e420,0x4b224b4b27b2e4,0x24b4b244b21e4b24,0x707700e702024b4b,0x4b721e09f0df9c1e,0x27575770e07070,0x277220025e727722,0xba2cc4b22002a2e7,0x420db2df2d42aab4,0x200e2a2cc2020240,0x2020e0200c0e2303,0x210e20db200e200e,0x76e2002212122100,0x247472e2002474,0x220221b6b1b7b2e2,0x9e0109e11e202020,0xe0a0e08b21e0dd2,0x9e19e02e1005fe1a,0xe7179e11e26e0200,0x7c8f11f1e740e780,0x13b0e790e72c5b1e,0x449e19e72e1707fe,0x2b4b1d2b64646446,0xe0dc0df29e0109e1,0x5fe1a0e090e02c21,0x9e11e0a6e02e100,0xdf29e0109e11e27e,0xe090e02c21e00a3,0x9e19e02e1005fe1a,0x722e0177e11e27e0,0x3e1a05fe17070720,0x429e11e727722002,0x70a2cc202020420,0xb77a0a2e05505007,0x5051e702e74e2df0,0x1e0a0ba0b1e05522,0xba0b3e01e2602df5,0x41f22e08b4c3e0a0,0x700e7cd2df777e0,0x2df01e71e01e21e,0xe0a0ba0b1e01e206,0x1e01e200f]) KE Lh Li rfl (by decide+kernel)
def MZ:=[M::E::Fy,M::E::Gr,M::Fq,M::E4,M::Gj,M::E::H::Fv,[M,E,H,A,Av,D,G,F],M::Ix,Km,M::E::It,M::E::H::A::FT,M::E::H::A::G1,M::E::H::Fb,M::FH,M::E::An::E7,M::HG,M::I5,M::E::Bb::EX,M::G7,M::E::IX,M::I8,[M,E,A,Ay,C,Av,D,F],[M,E,A,Ay,C,D,F,Aw],M::E::A::Eu::EY,M::E::A::Bf::Fh,M::E::GV,M::E::A::AL::Fh,M::Go,M::E::HX,M::Fr,M::GA,M::E::Gw,M::E::Hs,M::E::GF,[M,E,A,C,Aj,D,F],M::Hy,M::HR,M::E::FU,M::E::Id,M::HV,M::E::FW,M::E::Ii,[M,E,A,C,D,G,DE],M::E::GE,[M,E,A,C,D,G,0xffffffff30003000],M::E::A::B3::Fh,M::E::A::CT::Fh,M::E::GP,[M,E,Ay,C,Aa,D,F],M::E::Hg,M::E::Kx,M::E::Hl,M::E::F3,M::BG::EX,M::Gd,M::0xbaaabaaabaaabaaa::EX,M::Fy,M::Gr,M::E3,M::Ha,0x3030303033303330::E2,0x30303030f030f030::E2,AP::IY,AP::E4,AP::Fj,AP::IC,0x3130313031303130::E2,DV::AS::F6,0x3230323032303230::E2,AS::S::F6,AS::E4,AS::Fm,AS::E::Ka,AS::Fx,AS::E::0xcd00cd00cd00cd00::EY,AS::E::Hn,AS::If,0x32fa32fa32fa32fa::E2,S::Ax::F5,S::Au::F5,S::Hh,S::Be::E2,S::Ag::Fm,S::Ag::F5,S::BZ::E2,S::AE::F5,S::Gz,S::IW,S::E::Fy,S::GK,S::Gj,S::HG,S::I5,S::G7,S::I8,S::E::Jn,S::E::GV,S::E::A::Ap::Gy,S::Fr,[S,E,A,C,Av,I,F],[S,E,A,C,Aa,I,F],[S,E,A,C,I,F,Z],[S,E,A,C,I,F,Ah],[S,E,A,C,I,F,Aw],S::E::FU,S::HV,S::E::Ii,S::E::GE,S::Gd,S::Fy,S::E3,BD::I8,DW::G7,0x33003300f3f0f3f0::E2,0x3333333303000300::E2,DY::E2,DY::E::FW,Bu::E4,Bu::I8,Bu::Fx,Bu::E::GF,0x33ff33ff30f030f0::E2,BE::HG,BE::I5,D1::E4,D1::E2,D2::E2,U::E4,U::I9,I4,U::Fm,U::E2,U::E::A::Fb,Hm,Im,Ae::A0::E2,Ae::Ax::E4,Ae::Ag::E4,Ae::Ag::Fm,Ae::E::Fy,JR,Ae::E::H::Fl,Ae::Gj,Ae::E::E3,Ae::HV,Ae::Fy,JY,Ck::E4,Ck::IA,D4::E4,A0::E::IR,A0::FN,A0::Fq,A0::I9,0x4044404440444044::GT,D5::FH,0x40c040c040c040c0::E4,Ax::GS,Ax::Kq,Ax::FN,Ax::Fq,Ax::GT,Ax::FH,Ax::Go,BF::E4,0x4c0c4c0c4c0c4c0c::E2,A9::E4,A9::Fm,A9::Gp,A9::Fx,0x4f444f444f444f44::E2,Au::FN,Au::Fq,Au::FH,Au::Go,Au::E::J2,Bd::FU,At::Fo,At::H::FY,At::Hp,At::Ff,At::A::IZ,At::Hj,At::Fz,At::EZ,At::Jd,At::A::C::CY::Fh,At::A::Js,D7::EX,0x5d0c5d0c5d0c5d0c::E2,Cl::EX,0x7030703070307030::E2,Be::Fj,Be::FI,Be::Fx,0x7530753075307530::E2,Bl::FN,Bl::Fq,Bl::Fy,Bl::E3,D9::FH,Ea::E4,Ea::E2,Ag::GS,Ag::E::As::J4,Ag::E::H::Ka,Ag::FN,Ag::Fq,Ag::Iy,Ag::GM,Ag::FH,Ag::Go,Ag::Fy,Ag::H::Ft,Ag::GH,Ag::Hi,B9::E4,B9::Fm,BY::HT,BZ::FI,BZ::Fx,AE::FN,AE::Fq,AE::FH,AE::Go,AE::Fy,AE::Gw,Cm::E4,0xa8fca8fca8fca8fc::E2,Ar::Fy,0xaaaaaaaa08080808::FU,Az::Fo,Az::Hp,Az::FG,Az::Ja,Az::Ff,Az::EZ,Az::A::C::Dx::Fh,B0::Fo,AJ::Fo,AJ::H::FY,AJ::Hp,AJ::Ff,AJ::A::IZ,AJ::Hj,AJ::EZ,AJ::Jd,AJ::A::C::CY::Fh,E::0xb030b030b030b030::EX,E::Bo::Fo,E::Bo::GB,E::Bo::Ff,E::Bo::EZ,E::0xb3a0b3a0b3a0b3a0::EX,E::Ei::EX,E::BH::Ke]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem P9:LevelN true KA 8 MZ:=levelStep_fast (nl:=880) (nx:=Lj) (decHints KN 15764 [0xb1180fbb3e10beb1,0x1103e10b793f7110,0x1fbb747704e11e70,0xb2df710b77171772,0x7670b77462df717e,0x1e1ab7ab76b71d74,0xe10fb2df93f7abab,0x4aababa255220021,0xac3df20050040404,0x6c0e04c004c200,0x4645e2df6467b07b,0x1e2505226446046,0xf51e07b67b62022e,0xb62e0202e200202c,0x553e04e122057b67,0x30f0b11a0a04c500,0x1a0ba0b1e51e0ae1,0x10b10b151510103e,0xcec3df63fb2f2b00,0xb2bab6e2df10103,0x100b0b802dfaa0b,0xa04c52e050070701,0x702e77e2df0b77a0,0xba0b1e51e0505755,0x50b1e51e0551e0a0,0x1711001c2df5050b,0x3f12b771e547173e,0x1ab115162e171e19,0x11fb2df172b2b171,0x1ab1a15151012010,0xd3df23e036c3e054,0xdd2df466e04c4e05,0xe41e03e21e040644,0x7b622e01e202cf01,0x3e2029e021e07b6,0x41f56e05e10011e,0x11011771ccf715e,0xe1717121510101,0x4fe0a0ba0b25521e,0xda7b0ea93ca52520,0xfd2dfa0101eab2fa,0x802dfab1ab1aabab,0x7b7b0103ea0ba0ba,0xa4e10b0b52520202,0xe10e2df11ea1e51b,0x11257b011a10ea6,0x70e070e010b5115,0x7a0e0a0e02ae0550,0x525e0700e71e2df7,0xb25522e0501e725,0x6e02c2df2be0a0ba,0xdf11be0105e15252,0x51e01a8f04fe12e2,0xe57e09e1a0ba0b1e,0xb0e010b13e070701,0xdd2008b0e06c0e00,0x7077171a0a08b200,0x110e0110b1e011e,0xb0b2e0a0ba0b2552,0xf20a0ba0b1e21e01,0xfe018b15e04c2d,0xe25e0701e75e0dd2,0x1e21e011b3e01e71,0x5c2df2be0a0ba0b,0xe54337177e11e26e,0xf113b7db7d2f572,0x711ab4e172e130f3,0xbaba1e520020e101,0x74741e1fb2df17aa,0xe1541ab7ab72b1e5,0xb437341b71fb2df9,0x3b7d2f56c2df6e51,0xf0e13b2bdb7dbab,0x1fb2df130f05fe13,0x42f2b1e51b441b2e,0xdf51e1ab6e12b42f,0x11e541b41b1e57c2,0x4747174e130f171e,0x2b7ab70f3df572e5,0x64e171e130f30f11,0x20e10175e1ab1151,0xe17aababa1e5200,0xdf2ba2ba2ba541ab,0xdaa7b88a2b0eac24,0x99a34ffbaad90dfa,0xa2b2baa2b2b12b1a,0x20b11a10ba0b0b,0xc2df0ba011025522,0xa1da6ba667b2baa0,0x2b2b0b2b0b7b7b4e,0x2b0c2df0b2b0d2df,0xc2df6bfb0b60b60b,0x9a0bfb8c2df6b0ba,0xb2b12b2b12ba90b,0xba2e2b662b0b2b2b,0xb0b12b1a0b2ba0e2,0x60ba2b2ba2e2b662,0xb2b0b2b0b2b0b60b,0xc1df6b69c2df6ba0,0x7e1a2b2ba62b6a6f,0xae5f5a2e51b88a1a,0x5e130f3e2df11a99,0xba01e520020e101a,0xc7757b10ea1e1a00,0xf57572e57e0f0e72,0xe7ab7ab747470f3d,0xb776570e5771b4b1,0x50506c2df570e57a,0x25ab55441b5520,0xa2e54ba4ba5ab5a5,0xef3df52ea1ba1ba5,0x50a0e5a4b557a4b,0x21e5a51b5521b1b,0x1ba7ba1a7e150b05,0x7e11eaef3df5a2e5,0xe520020e101a0e1a,0xe157b11a100ba01,0x6e0611df27e0ce10,0x9e19e03e1007fe1a,0x10ce131011e27e0,0x1a0a07af200bb23e,0x71130f3e130f0b1e,0x25521e0103e106e1,0xb12121010a0ba0b,0xe1010030010010b1,0xe0a3e0801df2ae05,0x177130f710110110,0xe11e071712121010,0x7e0a0ba0b1e2de01,0x5505b23032201e2,0xc6c1e23300228b20,0x8b1e20314df1e206,0x4b29b220f04df220,0x2df43e265565e200,0x22fc2df20027b4bc,0x200e202525502200,0x252e20e50e21e020,0xc5b3373e2565650e,0x2b0309b85bbb5b31,0xeb202bd32df71eb1,0x15e07070bc2df2b2,0xf14df23e00b010b,0xd14df900004df20,0xe012e7171073ca0,0x23e03cf0b3e010b1,0xb1e21e010ba1255,0x13c15e071e0a0ba,0x72e094e0124df2ae,0x1e71e21e01e71e0,0xba0b1e2ee03cf12e,0x33632c461e27e0a0,0x1b441f3df5454554,0x31b441b5b44a24df,0x44b1e43b45c44334,0x54a4f46641b560e5,0xb4050507c2df540e,0x2551b5257c1e5441,0xe5aa0df57b500502,0xf441c1e43341b1b0,0x42c5b44134dfdf0d,0x9b40e80e433437c4,0xf10f40303340409b,0x47b1e4a4f7b1e410,0x2e4df0df44b0e47b,0xc2df04040b21df7c,0xdf4bb5656dbf7b4b,0x2027c2a4f27bdf0,0xb57b554b3b3b4b44,0xb84e1b234df1b7b1,0x1f57b9b889b1b887,0x7b4b5541b1b4b4bc,0x507b1b7b1b1b0e5,0xb5521b1b3e57b0e5,0x40e056050502521,0x1f21e04c4c2e040e,0xf0e08b0e08b21e09,0xb0e0ec0df0e0ec0d,0x1e0407b0e07b0e08,0x1e422e0203e26556,0x5252ae021e053e0,0x3e2050565652e02,0xdf4262df0e020e02,0xa83df4f52df02a3,0xf41f2c2df1c2df55,0xc0df0e24df28b041,0xf24df7b12f08b2e,0xdb2df412f7ba31df,0xcb2df5544362df00,0xf1df48e2dfcc2df2,0x2df1c2df7b47c425,0x2df025902df5502c,0x207b07b07f1df21d,0x59a1df57b58f1df5,0xdf7b2ec2dfdc2df2,0xdf2e040e040e09f1,0x7b2df0e05d3dfac3,0xe08b21e0ec0df2e0,0x4461e0407b0e07b0,0x2df3e01e41e21e06,0x1e21e023e027e0b0,0x26e0f1f2007b67b6,0xa2e51b88a1a3e11e,0xa0a02baa0e9aafb5,0xf2b7e12b2ba09099,0xb02b2b2ea0e1a30,0x20257b2e1a1e1aa0,0x22e51e2125e11e50,0x209b9b2299228b5,0xe125e19b62020992,0x200e2523e102020,0x3c0ea2badba113e5,0xbaab2f22faa7b88a,0x10a03caa0e9aafbf,0x1eb1a2b13c109019,0xa0b0101aa2b0eaeb,0x27b7ba1010a0a0b,0x5b23b20b0b525202,0x28b0e2dd4e24c0e2,0x9920209b9b22992,0x22b104df204df202,0x200e21b0e2eb1eb1,0x1011e210100b0b0,0xe7179e1225250e2,0x90e72c576e540e78,0xab04fe170e12b0e7,0xe72b71e51e72e171,0x11e51e41e5459e11,0x1e0634df29e0109e,0x5fe1a0e090e02c2,0x1e27e09e19e02e10,0xe07e0df29e0109e1,0x5fe1a0e090e02c21,0x9e11e0a6e02e100,0x2e070e070e01e27e,0xe08b21e0dd29e04c,0xe01e71e070a0e090,0x2de01b3e01e71e21,0xe11e27e0a0ba0b1e,0x5fe1a6e0556e0107,0xe57e09e19e03e100,0x5e0556e04c105e11,0x9e19e01e1003fe1,0x1010014e01e57e,0x12e090e028e02b,0xe01e71e21e01e701,0xba0b1e2ee010010,0xe050053e01e27e0a,0xe0701e51e25e08b0,0x501e27e01e51e75,0x10013e03be01e52e,0x1e0a002ae00c0010,0xe71e21e01e701001,0xea1e2ee010010e01,0x10be100e11e27e01,0x19e03e1007fe1be0,0xe04c3e01e27e09e,0x101e700fe0101001,0x10e01e71e22e0100,0xa0ba0b1e22e0100,0xe01e26e0fc2df2be,0xe0401e5de030e053,0x1e50501e41e03e21,0x59e021e01e51e050,0xc2e070e034e03e20,0xdf21e0c34df29e00,0xa1e0a34df91e0834,0x1e21e01e71e0703b,0xb1e2de0eb3e01e7,0xb30f0b1e27e0a0ba,0xb0e130f30f30b32,0xb36a0f0b0c3d2df,0x7d2df6bfb0ba0f63,0x4d2df6b0d0b76f0d,0x6d2dfab3b0b86ffb,0x3b42f2b90b254df9,0xb30fab2b30f30f3b,0xb6b2b666b0b110b2,0x2df0b2b2b112b1d2,0xb666b1c02df0e13d,0xbabab2b6b1d1d6b6,0xb0b10b10b10b10b2,0xb65d2df6bab10b1a,0xb1d2b66b62b6fbf6,0xc2e070e030e02b6,0xa0e08b21e0dd29e0,0x21e01e71e070a0e0,0x1e2de01b3e01e71e,0xb2e11e27e0a0ba0b,0xb0b60b60b464df0,0xb80f6b0b0b21f6b,0xb60b3e1ac0bb74df,0xe2df0b6b0b6b0b60,0x2df1719d2dfab0b6,0x93f0b4cf1d02df2e,0x6b0b6b0b60b60b77,0xf0b66ab0b0e2df0b,0x884df2e2df730c30,0x676fc7bd2df793f7,0x21f21f1e2df6b7fc,0xb7ab7cd2df6b21f7,0xb0e75cf4cfd02dfa,0xb0b6b0b6b0b60b60,0xd2dfabab0bfd2dfa,0x462df793f7ad2df8,0x7ab7ab71d76b7674,0xab6b1d1d6b6b666b,0xd2df6bab5f0df93f,0x66b66b61d1df6b6d,0x30f374e11d6b1d6b,0x736fc70cccf0b30f,0xd7e2df6be0f7fc63,0xf4e2df6b0d721f0,0xabdb7dbab3b780fe,0xcf0b0e1730f30f3b,0xd76b767415cf0e1c,0x71130f0b7ab7ab71,0xbeb1deb6beb666b7,0x10b10b10bebaceba,0xf6bab10b1ab0b10b,0x66b62d1df6b65e2d,0x220e11d6b1d6b66b,0x230e25b23230e20c,0xdb0e28b2e2dd4e23,0x30f2120e1223b0e2,0x212121210b10bde2,0xac1e2112210b10b1,0xe001fe1be2ebaceb,0xe1a0e090e050e058,0x21e57e09e19e00af,0x1e21210e21232321,0xe25252e20200e29b,0xb1b0b1e2a0e29200,0xb08fe21e9b5e20b1,0x10b030be29b0b9b0,0x10b0e30b13321101,0xb0b61170b0b31131,0xb1b0b2c5b0b0e50,0x20b0b4000b40b1b,0xb0b05f0b20b1b220,0xb60b40b0b40b0b7,0x220111e01041661b,0xe0110201b000e100,0x40ba01b04c200550,0xb040b40b4ce2df0b,0x28b00b5e00b0b440,0x1e07b0b7b0b20b1b,0xb0b20b1b22e01b0b,0xe014e0116e01b0b1,0xbe2df40b5e041f5a,0x1e424425e0400b44,0xb20b6b204c4e01b0,0x27b204fe07b0b7b0,0x1175b4311313317b,0x9942c5b440d0d0e4,0x41b2b4030334040a,0xb440402e47b47b2e,0x441b0b1b0baa1df7,0x1fe1441d21d20202,0xe090e050e058e00,0x57e09e19e00afe1a,0x111e0330011e01e,0x20e053e01b01010e,0x3ba1e02f2dfa1e0,0xe31e01e31e0202fe,0x2df2001ea1e21e05,0x1fe11e2026e0de,0x1a0e090e050e058e,0xe09e15e054e00afe,0xe011e01010e01e57,0x111e030012e0203f,0xe053e01b01010e0,0x31e01e3a0e0a0e02,0xdf2001ea1e21e05e,0x106e11e2026e0ee2,0x11a0a05052e00e10,0xea1e51e010ae130c,0xa0a05052e0101e11,0x2e107e1001a51100,0x30c1e1a0a05052e0,0xe5221e0221007fe1,0x121aadb0cdb0caa5,0xfe2df51e1a1155e,0x204fe01e50202055,0x31e02e3010e012e0,0x50e023e01010205e,0xba1e23e020e020e0,0xe030e01e27e0a1b1,0x20e06c0e053e030,0x82e032e08b0e020e,0x326e32e0309b0e0,0x50e0fe2df01e31e,0xdf2e034e020e020e,0x252003b0e03b0ee2,0x205053b53b1e0205,0x10e012e0209fe03e,0x1010205e31e02e30,0x20e020e050e023e0,0x27e0a1b1ba1e23e0,0x2e1220022001e11e,0x331e120205052e02,0xb0e25e51e1005fe1,0x5e150e101e1a0e23,0x303303301f2df533,0xfe2df05030301e50,0xb00300de2df02020,0x331e0df5e33b03,0x1f2df351b522e3,0xdf3b235353b53b33,0x301003033b3b21e0,0x12e0110011e010e0,0xe052e01010e02010,0x1e31e0a0e090e020,0x5b8e02e341e31e0,0xe01e1b5b1b1b5b9e,0xd0df3431b5b1b5b7,0x3df404403303030b,0xe0404024002f2026,0x40e340e340e34330,0xe03340e340e320e3,0x4041e343345e3030,0x2f20404002f24020,0x202f3b21e3b202f0,0x46e30381f3033b3b,0x5b4863df1b41b81f,0x3e33b43b45b5481f,0xf0e34337f2df3030,0x9b0e33b0e320e381,0x6b2e381f1e31b7e3,0x43b40e81f45b41b4,0xb3b3b5b1b1b5b43b,0x5b81f3b5b3b1b3b1,0xb3e030e030e03b3b,0xe023e0d63df0e0e,0x3ba1e0273df91e02,0x29e05e31e01e31e0,0x2df200a88a1e2be0,0x1130701e2026e03f,0xe11e7177130b3110,0xb75b747b73df0b70,0x7300303302b7ab75,0x7a88a25b5b220027,0x2df5b4ab6b75b64e,0xdf71771775b0e44f,0xb74772f1017706d0,0x31b3002b7ab74b7b,0xf2df32200771b737,0x4cccc1e21e0a7376,0x1e3ab0e45f2df2d,0x283df40440330403,0xe30e040402405b20,0x224f2df0e41b0e40,0xb0e47c0e422445b4,0x5b323434330e0309,0x5f2df47b34344344,0x2040405b24024040,0x5b23b7c7c3b25b5b,0x3313310e35b5b25b,0xb74b70d73772f117,0x370073303303b73,0x6b33a88a2cccc230,0x7f2df2d376b0e377,0x330e400e4043b0e3,0x5b44d83df2e40e34,0x4240e3440408e454,0x9b0e47c0e420e45b,0x5b3433441b0e3434,0xb2e45b5e43434344,0x73e5b1b6b1b3b1e5,0x93df71713e712e71,0xe75b0e75b0e74770,0x5b7810fe73b0e790,0xb883b1e5b48845e7,0x8484488f2df5b443,0x70105b885b85b848,0xb93df01013e010e0,0xa0e090e020e023e0,0x1e71e21e01e71e0,0x200a88a1e29e029e,0xeb11e2026e09f2df,0xf3771710eb1fd1eb,0x2df01b7662df6f2d,0xd3c3df4c6b4040af,0x1b4c4c006c6c09,0xb07b02504c206c1b,0xdfc03df3af2df447,0xb382df282df44e03,0x4562df005f2df436,0x424c44c4c26b41b4,0x6b220e00e1b7b47c,0xf2df9b7b224c6b4c,0x9b7b07f6b503dfb,0xb04c24c02000e1b0,0xb24c1b4c1b207b07,0xc7b24c4c21b6b1b7,0x3cfc3dfaa424df4,0xfa8aab5c3c0cc3df,0x1b1173e31331bf2d,0xe303b73b71b55737,0xe373762df72e3700,0xa21b1b2300307700,0xe31b3771b71ba88,0xf1b373b73b71b71b,0x312e3131b0e3df2d,0xb31b1b1711b1b70e,0xb71b1b5751b1b731,0xf1e33b1b1b73b1b1,0x1b1b1e33bbe3762d,0x20e1b21b30303377,0xf1b335e1b1e31e3b,0xba1e1b31b6e3ef2d,0x3e3dfa2ba2e82bad,0x737a99afbaada7ba,0xc22002a00a88aab3,0xf8a8aa6b08802ccc,0xff2dfad7b88a6b71,0x1a2e81aeb1aa7b7b,0x7a99a1b55a1ba1b1,0x8aab37ab73d03df3,0x21b1b220020aa08,0xb88a1b8a8a1ba088,0x71aa1b1b003df1b1,0x6c0b0110113e010,0xa02020e00b11010e,0x776b730e76b37a0,0x200a88a1e24e027e,0x3120e0103df20aa2,0x11e0ebeb0110e010,0x2020e00b11010e01,0x370e372e303a0a0,0x200a88a1e24e027e,0xe020e0203df20aa2,0x35e02004e3df04f,0x42e322e341e3033e,0xe0203df3e028e03,0x9b0e020e020e01b,0x3e21e3b1e2003b0e,0xb1e09d6b3e07070,0x20e00b0e02b0e03c,0x27e0773737a09020,0x882200a88a1e24e0,0x1b2e320e0303df20,0x3031b1b41b1b40e3,0x4fe3df31b300e38b,0x1e31b41b45b5455b,0x31b8e31b0e3862df,0x2df341b41b1e33b3,0xf300e303ef2df3df,0xb43b40e1b45bee2d,0xb1b5b1b1b5b34343,0xb0e31b0e3231e1b3,0x5b1b1b5b333b0e39,0xe08e3df1bbe01b1b,0xe48e05005d4e08b0,0xb001e43e232e0401,0x1b1e201b3e028e01,0xe09b0e020e0201e,0x47c7c44e33e2007b,0xd431f5b45e3df7c,0xe3033b9b87c845b,0xe37c6e37b1e37c30,0xc45b47c47c4e39b0,0x47c883b9b431f7c7,0x1f31f5b00e3037c3,0x9bda1df883b9b5b3,0xb831f85b1b2e37c3,0x9e03437c2e3233b9,0x1e403fe02006e3df,0x9f2df04048843e2,0xe025e03f2df032e,0xf09b889b1e24e09b,0xe0203e21b2e0303d,0xe1b0e81e1b07b022,0xb9b81b89b1b51b55,0xe1b081b88b1b01b1,0x1b3b7b3b7cdf3df0,0xb483841b9b889b7e,0xdf1b9b889b7e1b31,0xb1e1b01b1b808003,0x81b83e9b1b89b1b9,0x1b1b281b821b1b9b,0xb11a881aeb11bbd8,0xb8a0e9881b55a8a1,0xa82b8a0909980802,0xaa1b0e8a38373787,0xdf1b8080aa8080a8,0x81b28202021e8403,0xd0fa2ba882badba8,0xc8a0e988fba4da8a,0x373c8a0909980803,0xa080a8aa6b0e8a37,0x1e8503df4d8a0808,0x2e71788cc2820202,0xe74771b71713e71,0x72b0e790e75b7575,0x5e75b787e7ab05fe,0x441b881b1e5b4884,0x848848448603df5b,0xe070105b885b85b,0x3e07e3df01013e01,0x1e0a0e090e020e02,0x29e01e71e21e01e7,0x3df200a88a1e29e0,0xf6b8e31e2026e070,0x3844df6b16b16ba0,0xd6b0d6bfb6b3a0f,0x3b3b98983b3bfb6b,0x6b380dfab6b02fe3,0xa0fab6b6b2e3a0f3,0xe6b1e33b883b6b6b,0x3dfa0f333b883b1,0xb6b3b883b33b6e3a,0x4dfebeb166b94df6,0x6b0bfc171fc0b736,0x7cd6bac6bc74df4e,0x6b5c3b2e6b336b2e,0xb6b7662dfb03df3b,0x3df5e6b661f66b76,0x311e36b61f6b6bc0,0x361f6b1716bfc73e,0x6b0d70d6be0f73fc,0x3e30e3b70e3b7e0f,0x6b6b2e3fc37cd76b,0x2fe373b73b6b72d7,0x3dffc331e3b1e6b0,0xbeb11e3b33b6e3e0,0x1e1b11a1a8108811,0x13df5c5ba99a1b55,0xc5ba72df5b113df0,0xb21b1b28872f72f5,0x1b1b2f2f8f2f8221,0x1b88f2f0e1b28822,0x1bf2f1b1bf03df1e,0xb2b71fa890881e2b,0x9afbadadfb0e2ba2,0x2b882e2b5b2b5ba9,0xd22b82b8222b2b22,0xfd3f2b2b288222bd,0xf71f2b2b886b6b71,0xe2b71f71f213dfd3,0xa089812b32b32b10,0x1baa1a11b9b0e2b0,0x2b52b21b21b08082,0xaa2baa18180a21b5,0x1b881b2b1b1b2b2b,0x2ba82b8a1b2b2b1b,0xa1b1ba881ba1ba2b,0xe1b881ba88a1baad,0x8bdbd1b1ba81b8a2,0xa82b82b88bd8bd1b,0x13e010e03010a88,0x10e020e058e09b01,0x1e21e01e71e0a010,0xe22e095e026e01e7,0x30101e27e0a99a1,0x58e06c01013e010e,0xe0a1e08b91e020e0,0xfe01e71e21e01e71,0x7e0a99a1e22e0900,0x6f29b0e25b23b2e2,0xf2f929b922997e26,0x920202990e2db797,0xe20202e2a09097b9,0x5052e00e10106e15,0xe142f413df11a0a0,0x1e1a99a1e51e0108,0x8abe1001a5110a00,0x13df11a99a1e51b8,0x901e52002ae142f5,0xe057b11a1991109,0xe06c0e053e040e03,0x32e08b0e020e020,0x5541e0409b0e082e,0x51e048841e03e24,0xe0205252088e022e,0xb1e03e20505857b1,0xb82e1b3e54b3b3b4,0x1b4b4bc1f57b6e81,0x1b81b1b554b5541b,0xb83e583e50507b88,0x58050502521b5521,0xe01010e010e03010,0x52e01010e0201012,0x41e020e090e020e0,0x2fe04882e41e01e,0xb881b7e01b882e1b,0x114e311303313311,0x1b1b551b31b1b117,0x6d2e36d2e33b1b3b,0x245b20e33b3962df,0xe3b21b1b21e3231b,0xb1e1b2e31b32e1b1,0xe3713df1b331b1e3,0xe1b0e312e3131b0,0xe1b31b31b1b11b1,0x3b0e1b3b2e1b51b5,0x1e33bbe3962df1e3,0xe1b21b2e31b31e1b,0x5e1b1e31b31e3b20,0xb31b6e3813df1b33,0xe1017ae171e11e1,0xc11a7ab71e52002,0xab115164e172e10c,0xbab2b1e51e4170e1,0x541ab511470e12ba,0x707072704fe174e1,0x70e1a0e790e75e52,0x3e1ab5e152e14ae1,0xe5459e11e71e51e7,0x7170737171e51e41,0x8b71717071707071,0x2757572727171727,0x5e75bde7a0e790e7,0x1e1b1e5b1e4de7ab,0x1e5b6e4c13df5b44,0x1e520022e1010ce1,0x33df11abafbc3dfa,0x2002010ce1243dfe,0x1a251df133dfa1e5,0x1e51b661ba8f102e,0x10122babfb23df2b,0x23df1fa1df1a1515,0x111ea1e51e07e153,0x1e08e1343dff33df,0x51010a8f101ea1e5,0xf023df1001a1a151,0x220a8f05e1062d,0x95f623dfa21e50e2,0x3dfe23df223df11a,0xdf482df11443df04,0x101f13dfe13df582,0xe1a1ab1215121017,0xaa221e51e21e0220,0x18f08f633df723df,0xdf20a0a05021e0aa,0x2020203d1df50423,0x661b2e1a8f7e1525,0xb26f923df2b1e51b,0xe1543df143df1e12,0xbe8f61b0b1a8f05f,0xdf2b0b5e51b6e8f0,0xb2bcaf0bc33dfa23,0x61b1e5823df59e12,0xf5e1003fe11e561b,0xa5e5221e0221523d,0x1aa9f31df9033dfa,0xb0105e1523df0bfe,0x50551b0e8f0e8f01,0x9fad33df02ba500e,0xe150e100e1212b08,0x110b1df0e1a0e150,0xe502020550f23df5,0x1e51e01523df9e11,0x1019e01007fe11ea,0x1a0e150e150e100e,0x23df11e57e011a0e,0x2523df00e1162df1,0x1df533dfa2552200,0x1215121017101a04,0x20a0a05021e0a1ab,0x20204d1df50233df,0xe8fe8f1b5e152520,0xbaafb33df2b1e51b,0xb1e5933df50afe12,0x314661e52b1be8f1,0x64b0e0b117133113,0x53df1c66db63b66b,0x266b220026672f6a,0xb0b66b1c1c7b6ec6,0x716b0e6643df6b60,0x1c64bc61b4610012,0x7101261743df2424,0x43df61b641b61017,0x43df2d8fbc24224b,0x2441ebeb11bc1c18,0xb4bbcbc72f112177,0x222bbcb7f2b4bbbb,0xbc1b1bbc1c0e1bbc,0xb7fbc1cbca43df1c,0xbc2bc224d8f4bc22,0xcbc943df1ebc272f,0x120131eb61bcd8fb,0xdfa43df6a82df617,0xffc6221b1cfc4b62,0x2236c6c66262c43d,0x62264c4c0e26c26c,0x5b662622524c226c,0xf653df253dfc43df,0x882df5b682df953d,0x843df643df6b82df,0x43dfa62df22943df,0xdf21e4c261b1b67,0xd0df441dfd43df2d,0x24c64c6b2e20e1b2,0x53dfe43df2d0df62,0x22d0df2d0df28f63,0xdf24c24c1e20e1b2,0x64c1b22a81df22d0,0xc24c4c21b61b624c,0x2622b0d3df1734c4,0x8dec1c5bb7f5b1c6,0xdf77f2b7fb7f61c6,0xdf620266d0fa8d43,0xb66d0f8dc82dfb53,0x6116b62e43dfa2f7,0x1121330e16336b33,0xfc1c117116332030,0xdbdb3b4b0d0d4b1c,0xf6d1c1cb43df1c3b,0x6b6cd1c0e61cc62d,0x1cec6bfc1c6b6b66,0x1c01b01b1c1b1cec,0x1c0221c045b21cfc,0xec1c7b2dddd226c0,0xc253dffc1c1cfc7b,0x82b2bdbdb2bec0e1,0xfb8d8dd0f88ad0f8,0xca60e96afb22f22f,0x43c3c62920902a23,0xdfb0dfd0f8d1c41c,0xb266d0f8d01b01b8,0xe8d353df8d8d1b01,0x2dd26c8d02028d21,0x6eb6166b6131e6dd,0x6b0e0bfc161fc0b6,0xdf6cd666b66b66b6,0x60b6fc60b665ba82,0x6b53df66b66b661f,0xe66db62df553dfec,0xb60bfc60b66b66b0,0xb6b0e6653df6b666,0x3616b61f636b3616,0xf61616fc661f636b,0xb0d6e0f6bfcfc661,0x6bdb63b6be0f60d6,0xc853df753df3b6db,0x6cd6d6c62df6d1c1,0xcfc6b6b61f66fc6b,0xc6ecb81df6dec6bf,0xb6b61f66fc6b6cd1,0x61cec1cec6bfc1c6,0xd66b66b6661f66fc,0x6953dffcfc6bec6c,0xc6b61f66bfc6fc6b,0x2b112bec6bfc6b6f,0x2b0112b0e010c0e,0x11a255220020b110,0xe04e2b7acac2b70b,0x2b2ba2cccc220020,0xc81df2b2b02b2b0a,0x1dfc53dfcc2b222b,0xbac2b7ac02b0c75d,0x101a8e1c81df2b02,0x110b0aa1e520020e,0xb1b1a8e142fd53df,0xba0e11ea1e51b7b7,0xf1c0b57b11a15117,0x2100310b1323654d,0x6c00b20b0b05f0b1,0xbec0b20b6b0e20b0,0xc1c310b130b317b0,0xb6b0b60e0bfd0b1,0x1c0b663b0bdb0b4b,0x6c0b0b22e1174df,0x50e20b06c00b0e27,0xb10b17b0bec0b25,0xb70e30b110b0b11,0xb0b73b0b6b0b0b33,0xe53df6b60b6b1170,0x4b6466774df1c0e6,0x6c062266b24664b,0x6436367b6ec64c26,0x4b66b6b4b4bd82df,0xf660e3664b66b0e6,0x6b0e643b65c6643d,0x6e53df0e66b6b66b,0x884df1eb6b6b66b6,0x220023a3df1eb2e1,0xf1e1eb1aebaba255,0x172b2bf13df1e13d,0x220028e12441d114,0x8e132112b6ac6255,0xb3e21126262e2332,0xe772f000b1771b0,0xbec0b20b1b22002,0x30e0b1b0b730b37a,0xb1b0b6330b771b3,0xb60b771b0b1b0b5b,0xb166f53df1b60b1,0x55220022127e10c1,0x5e130b11a0b8c0b2,0x5c0b20b6b2233212,0x2660b11220e13b0b,0xb4bc0b1b40b1eb1,0x1240e32df041c1eb,0xb130b110b2eb722e,0x11e32df72300321e,0x2722e140b00063df,0x1c47b25522002e27,0x7117b422010141c4,0x1027200e20040033,0x3630022163df1e21,0x5464b0e4643530e4,0x6c04221c4246454,0x431c3441c47b4c24,0x44b7b441c040430e,0x422fc0dffc0df200,0x5c3b02f2743df030,0x4fc0df404b403b5c,0x63dffc0dffc0df4,0xfc0df4bb24163df2,0x2552200202fe10ec,0xe102e132114eb42b,0xdb2a2e20023e1eb0,0x10e710b1003e2112,0xe71b0e70b2e711b,0x317ab7a2cc722002,0x12001001a7070731,0xadbdba2cccc221,0x44263df2d4cccc22,0x624df02f1e35b2e3,0x3df0e350e38b21e3,0xb0e320e302f0e31a,0x2f1e323e39b0e33,0x4221e33b3302f6e3,0x4b2163df063df422,0x202f202f0e2312df,0xd202f220e323b23b,0x4b02f4b23b23b220,0xb202f3b21e3b202f,0x2200221205fe13b3,0x5e131c112ab2a255,0x3babab3b2e200210,0x4140e2112e201e1,0x2341412320e41434,0xa42254541e214142,0x24422e4220e49494,0x5e242421b2e42442,0x21b1b0e2440e2424,0xb242422422421e1b,0x200271702fe11b21,0x1ebeb117eb7a2552,0xb5bbbbb5b1e4177e,0x6747171e12babab2,0x1147ab72b71d74b7,0xeb7674704fe144bb,0x1eb0e17eb72b7eb7,0x6b0b60b60b1703fe,0x3df12b0bac0b4b0b,0x63df4b2e1bb5e136,0xd2b66b62b6bb6b64,0xb40073343e12b4b1,0x5220023e14337eb5,0xe1eb5b1e14889b25,0x1411363df1474743,0x14112b5bac2e5b0e,0x450e4563df5b415b,0x42434540433e4340,0x4404304424242c0e,0x42cbe484849b48b2,0xb8e42c5e4463df9e,0x1e4563df45b2c2c5,0x5b42c44b51f4b10f,0xfe11e42c2c5b2c2c,0x575722330300e306,0x705fe17790e7a722,0x9e127271e21e31e1,0xe10b113b23b27e3,0xe120e100e10b110,0xb15120e10112110,0xb2e10b2e10b110b1,0xb5b0b0b330b70e30,0x1170b763df0b73b0,0x66663df4b62b0b55,0x64660032c6636355,0x64b2664b4b604b06,0x436364b64b620022,0x4b4b54564b4b32c6,0x60e3665b64b0e655,0x4b65543b65c681f6,0x6663df0e64b6b64b,0xb31b0b4b4b554b0e,0xb17100310b130,0xb20b1b220027772f,0x310b130b31a0bec0,0xb7713311b0b70b7,0xb0b1b0b5b550b611,0xb61b0b0b1b60b771,0xb0e323e366863df1,0xe35b3320e34b0e34,0xb0e33b0e320e34b0,0x34b1e354e34b5e39,0xf681f963df81f62e,0xb5b64b55663df681,0xb5b60e31e3b5b4b4,0xb64b563b63b60e54,0x4b3b5b3b5653b654,0x30e700771b3b3b5b,0x2200217100310137,0x771b7aababa2cccc,0x41e7763df0b73131,0x1331abab71313737,0xdf2d47db73b7555b,0x1e82b112e2b44963,0xb112b4e192b91e2b,0x2b2e92b91efb1e82,0x912b12b18183b2e9,0xe81199113b911911,0x2b2e930e93982e93,0x4df773eb0e12b2e9,0xc00e730c3ebdca6,0x200277eb77eb0c70,0xe00eeb7eb7a2eb72,0xa221ecc1e21e0220,0xeeb00aa90c90ca,0x2099fa00ca02023e,0xeba20ecceb0e2002,0x6d1df20c63df2aac,0xb0c2e7a2cc202020,0x1e24e0ac101e7073,0xa00ac00ac0aca99a,0x23e0eb000c223e0,0x1e032e03099f0a20,0xe021e06e32e01e3,0xe020e020e023e02,0xa88a1e2be02be02,0xa4df22e30031e27e,0x2200226e3008e33,0x2202022e0220220,0xa0e298e23231e022,0x33b883b4e230e030,0x30330330e63df23,0x73db773db70071e2,0xb72200277db77db7,0xebac000c0c797a2d,0xa02023e0ac000c00,0x21e0221e068f900c,0x2aa1e9aa221ecc1e,0xa1e9a21ecc0e2002,0x207d1df20f63df2,0x94e08c04e7a29202,0xeb0ac1e91e27e0,0x20023e0ac3e09922,0x2e0301e71e068f09,0xe0eb001e71e21e07,0xe01ea1e22e0eb04f,0x91e03ba1e020e026,0xe30031e29e0fb1df,0x3df3e30301e3b6f4,0x30e02020612df0c6,0xa9f803b3b3f2df00,0xe63df32b6fb6f20,0x823b6f33b883b330,0xe42e03033b3b2b6f,0x2c0401e822e03e21,0x201e24e086e025e0,0xf2e0f63df01e81e0,0x22e0203e2020852d,0x74741e0a9f08ae0,0x79782e22e022e03,0x81e21e022e020bfe,0x30e020e021e0899,0x1e2026e021e020e,0x701e71e21e01e71e,0xe91e207fe0734df0,0xe0201e201fe0eb01,0xb06fe1fb1df09022,0x3bcbcb3b1e51b331,0x31b3553473df59e1,0x40202445e11e531b,0x94a422545422de14,0x24245e208fe14494,0x242422422429e121,0x11573df11031b21b,0xf7cb7a2cc7220027,0xa0a02022e011673d,0x21cb1a1cc1210120,0x20202057f20773df,0x123212323212a2cb,0x2120202124223212,0x1e2a0e292e25250e,0xeb4eb45e20b41b0b,0xbe21b0b1b0b08fe2,0x55e120e104e107e1,0x60b07fe1c73df5e1,0xc2b0b4b0b6b0b60b,0x1d74b76742b2b0b8,0xb6a73df4b7ab72b7,0xb1d2b66b62b60cf6,0xb101330b03302b4,0x2200277300313100,0x6774141a88a25b5b,0xb45b45b770b110b6,0x6b45b76670e45b45,0x436443632c0644ab,0x62c2c2644634b060,0x4b6068b24b625b2c,0x9b4b8684b9b62630,0x42c5b46442c461e4,0xf62c42c446645b2c,0x42c45b64b4b4a73d,0xf4f2df46a01df64,0x64b65b62c6451f41,0xb4b4b64b10f664b6,0xc2c5b2c2c5b9c2c5,0x21232001065b65b2,0x2421210e23210103,0x92e25250e2121e01,0x1e024747200240e2,0x2022e020247472e2,0xb1b7b2e200202020,0x1e202020220221b6,0x63df410b1c92df11,0x6c01122116c0b113,0x17b1f0f121512211,0xb70b70e10b1e10b,0xb0b75b0e0b460b7,0x6d73df4b60b6b117,0x3df46366f92df40e,0x62264b2a73df6646,0x47b620f64c2606c0,0x644b446464e73df6,0xe640e65b64b0e64,0x4b40e64ec620f65b,0x4b66d73df0e64b46,0xc1ebeb130b14b4b6,0x161c73df11873df0,0x2e1ac10c16b16b16,0x4b0b6b0b60b60b17,0x110b72e12b0b0c0b,0x73df0c11eb11660b,0x10d0e1fc0e133e19,0x13b0e1db0e1e0f0e,0xb72b71d74b76747e,0xdeb4beb666b1e17a,0x4b9e12baceb2beb1,0x2b6ad1df6b6e73df,0xb0e72b4b1d2b66b6,0x200281f0b7700730,0x11b0b7a7ab7275b2,0x110b77177170b717,0xb0b1b0b5b0b5b0b6,0x3df5b60b5b60b771,0x2110b06c40b166f7,0x5210010e21b40b32,0xc0b40ba0b0c0b25,0xb60e240b440b40b4,0xac0b0c0b20b6b220,0xb660b6b0e20b0b2,0x20e4114400b33441,0xb54221200b0611e,0x224a490b9440b225,0x4244226620b440b4,0x60e24246e2420b1e,0xb1b0b20b1b0e20b,0x21d262622422421b,0x1b0b41b0b210c11d,0xf024483df10c260b,0xc10cbc0c11e24092,0x1bbc1c0e1bbceb1b,0xbc10cbceb10ebc1b,0xbc1cbc383df1ceb1,0xbbbb4bbcbc2e443f,0xd8f222bbc43f2b4b,0x1b3001ebc1e2bc44,0xe41b44016c041343,0x4134583df3224000,0x104101bc7b441010,0x40110bc22bc00400,0x24bc42b4bb44b774,0x17a3df0e1442d2d2,0x22111d3df211210b,0xf1215122116c011,0x21e1011683df7b1f,0xe200400337117b11,0xf0f22b5e27202201,0x40022083df1e2112,0x436355438a3df346,0x73df6452d3df5464,0x4c2406c042244b2a,0x43783df347b420f4,0x7b444b44b040430e,0x304224b4b20044b,0x3b5c5c3b5b2843df,0xf1e44b44b4404b40,0x20f4ec5f2df0e4d8,0x44b24083df20e4b4,0xc3e19a3df2e14b4b,0x883df02fe10e3dfb,0x8fbc2f0fde1bc2e1,0xc22bc24d8f42724d,0x12bf0ff0f2b229c9,0x2b2bc222d22d220e,0xb2bc22183df4bbc2,0x4b4b42b29c242424,0x434b543aa3df34b4,0x4b4b44b4b5454b4b,0x4b44b444b444b4b4,0xb4b4983df34b44b4,0x4b44b4b44b44b434,0x420f4b44b4b2e44b,0xfbc4d8f4bc1e4b0e,0x4bec20f20fec943d,0xc6e4b44183dfbc5e,0x171004ec4ec3e4b9,0x1b1e730b317131b3,0x22002b73df0b771b,0x73131a7ab7275b,0x120010701172fa77,0x2fadbdba25b5b221,0x5b5b2275b40e7007,0xe30e244283df5b4,0xb25b4724df0e5b22,0x4b5b5455b5b48b25,0x5b5b4225b45b5b22,0x30e2339b5b5b4a3f,0xb32343435b45b323,0x22a3f3435b435b45,0x3df4b083df4b4224,0x23b1e24b24b4b218,0x225b25b220e32a3f,0xb4b3b21e5b25b25b,0x1e15b5b25b5b23b4,0x10c1eb130b1e130c,0x1c73df0e1484df0e,0xac10c16b11d16b16,0x43df33483df172e1,0xbdbdb3b4b0d0d4bb,0x583dfeb2df177e13,0xbbbbb4b6f2df1c1c,0x683dfaa2b0c0c2b4,0x11bd1df783df2d11,0x11673df0102e130c,0x1e0103e1a11c84df,0x100a0a04e11ea1e2,0x10c3e130c0e10021,0xc383df1eb2df06fe,0x4bbbbb4ba43df1c1,0xceb1c1e12b0c0c2b,0xb2b2bebbbeb4beb1,0x5e1883df12b2bace,0xb983df4b2e1b11df,0xc1c2b4bcd1dfbbb,0x400302b4bbb2b2b,0x20e41a4df44773df,0x8e00e43b4422e03e,0x21e03b3e0201fe02,0xe20201e3b1e0201e,0x211340b210211e03,0xe20e120b2232311,0xc37242425521001,0x20021b422434473,0x1b203bdbdb3b2e20,0x42144e20c2ac7e20,0x4122432141132412,0xf40c3eb424247e21,0x442eb41b43ebe82d,0x42e2eb4eb424eb22,0xdb0c6b226b6b1e24,0xc1b0e24422acdb6b,0xc21b6b1b6b24c1b4,0xbb2bb2424224c224,0xc75752e71e0770e0,0x72257571e21e0229,0xc3e71e07a0e7ab0e,0xa2e722770e21e029,0x70702022e077077,0xaab4ba2cc4b22002,0x240420a83df11f42,0x31310330a2cc2020,0xe03340072e310100,0xa88a2cccc22305f0,0x4b3741105f2e3131,0xe346b43b43b40d4,0xb00e40e306e346b7,0xe322e4b24b2c4b54,0xb9b3b8b34b303301,0xe34bbe39b3b83b83,0x4b44b4b44b44b4b6,0xb43b43b7f2df2e34,0x4b31e3b1e34b31e4,0xe11e30e3b4b3b3b3,0x3df4110110b11321,0x6c0112116c0b1136,0x17b1f0f121512211,0xb70e371e10b2e10b,0x70b0b75b0b0b0e30,0x83df4b60bf0f5511,0x630063634665566c,0x63df460bd3df0663,0x20f62002264b2664,0x550e4346436367b6,0x665b64b0e65544b6,0x5543b65c65b660e3,0xc83df0e64b464b46,0x171774b4b5564b66,0x7700730b310130b3,0xa7ab7275b220020b,0x31770b7317130b31,0xb5b550b6110b7713,0xb5b60b771b0b1b0,0xe566d83df5b60b1b,0x26563df426245b60,0xb5b65b5b264e35b6,0xb5b5b6a3f5b5b625,0x50e35b45b3634349,0x343435b45b34330e,0xb55c83df6465b446,0x34a3f43b45b45b64,0x5b65b60e55b5b60e,0x3e5b565655b65b56,0xeb1130b1e130b1e1,0x160e1eb1ebeb11eb,0x2e1eb1eb1eb1eb16,0xb4b0b6b0b6330b17,0xb70e172e13b0bdb0,0x94df40e60b10b110,0x473df32c1e342c6f,0x3b63e35b1b61b5b6,0x45b3e31e53b3b63b,0x5343b43b1b2e341b,0x31e51e35351b1e53,0xb1b1b5b359e31b1e,0x40b0b1e11e31b1b5,0xb00b0b32300230b3,0xb25522e121b40b01,0x127e130b11a0b1b0,0xbdb0b20b1b22332,0x660b10b11220e13b,0xe2de1321e0325e1,0xfe12290e240e2525,0x9e1020202021e008,0x1e11e20202022022,0x11c11c130b1e136b,0x11c16b16b1eb2e16,0xb4b6b336b172e11c,0x2e13bdbdb3b4b6b6,0xb6b4b6b6b116b007,0x81e13906fe16b1c4,0x2e92b94bfbfb4b1e,0x3e804fe170e9792b,0x2e95b2e982e982e9,0x1994dfe64df4e12b,0x680b865b0b1710fe,0x11f0b11f6b5b0b5b,0x2b90b98c3b0b5b4b,0x71d74b767473e13b,0xd5e1e83df17ab72b,0xdf6b6f83df4b2e12,0x4b1d2b66b62b6dd1,0x4742e7441744172b,0xe844748747474787,0x5b40e74414145b40,0xe498985b0e45b0e4,0x475b4770e80e7470,0x3b1e5b4884787447,0x885b2e8448443b88,0x2b3b2b10e2b12b5b,0x2b2b92b93e2b888e,0xe2b12b12b3b2b0e9,0x2b5b2b5b2b1e85b0,0x9193b2b5b0e2b11f,0xb88193df3e2b72b1,0xfbfb031dfabfbfba,0x93e2b882b2b1e92b,0x1df4d8293dffb2b9,0x4e72b992b89988ed,0xb6e72b06fe710e71,0xe717172b7795e7f,0x11f0e75b0e780e74,0xb48847717173b0e7,0x9988448442b992e2,0x6fe1335e12b992b8,0xbf32df5b745b0b0,0x5b46641e1e83df17,0xb1e1814883b45b4,0x985b0b0e5b0b0e5b,0x5b0e181e13b5b90b,0xb5b6493df0e5b5e1,0xe45b885b68685b65,0x5b2c42c5b42c43b2,0x3df2c3b82c844884,0xdf8442c45b44b4f8,0xb4883b8f2df48fd0,0x88493df5b5b2c2c5,0xc5b3b883b5bfd0df,0xe82c3b82c85b40f2,0x6861865b5b61e5b1,0x8982e5b868685b81,0x6765b862b2b65b89,0x689981e5b8668788,0x668665b61686165b,0x65b80e989965b65b,0xe8619190e865b88,0x899861e98868865b,0xb0b1710fe130c1e1,0xf6b5b0b5b680b865,0xc2b0b5b4b11f0b11,0x67473e12b2b90b98,0xdf17ab72b71d74b7,0x3df4b2e12d5e1793,0x6b62b6fd1df6b689,0x64df1e12b4b1d2b6,0x21e022100efe1cbc,0x98c98caa221ecc1e,0x2ba02022e03e1aa,0xf22e1cc5e1212b0a,0x20200e1df20a93d,0xe7cbd64df77a2cc2,0x9a1e24e02b0c0702,0xe0a002b002b02ba9,0x23e01018c22002b1,0x1e02010e0100a200,0xe047871e21e04747,0xe020e023e0101021,0x1e29e02be020e020,0xdf25e11e27e0a88a,0x22002204fe14a4,0x20202021e01e121,0x1e1a0e298e21e101,0xc93df0e25e120e10,0x70071e2020220220,0xb2b73bdb17cbdb17,0x727db22002db2b7d,0x8c0012b0018ca79,0x902ba02023e02b0,0xecc1e21e0220e02b,0xe200221a1e91a221,0xdf2a1e9a20ecc2b0,0x2020201e1df20d93,0x1e094e00c04e7a29,0x102b1e91e23e02b,0x23e02b3e099220,0x5b22c42c44004092,0xf3b884200222c42c,0xdf0e020204b0a93d,0x20803b9f2df00ed0,0xdf00c93df222c2c,0x240f2c23b883b2ed,0xe42e02022c3b22c8,0xe030401e81e03e21,0xe0201e24e086e025,0x4b2e0d93df01e81,0x8ae022e0203e202,0xe02010e01047472e,0x10209fe087972e22,0xe089981e21e010e0,0xe020e020e020e021,0x315fe11e2026e021,0x25250e2330300e31,0x21e31e121a0e292e,0xb3e11e27e39e15e,0x255220021709fe13,0xb6330b1711a7eb7,0xe13b0bdb0b4b0b6b,0xb10b10b10b10b73,0x10c37171716610b1,0x1717171711711377,0x71e137072e171717,0xe75757720e720e70,0xb6b0b60b60b0e12,0x6449e7ab0bab0b6b,0x11d6b1d6b6464644,0x11e3004e37e1335e,0x80b2552230b03033,0xe1310b7470b9b0b,0x3b0b3b0b4b0b6b0b,0x1a3df4b310b130e1,0x604466e34de306e3,0x46ef0df4260e3440,0x60e3033038b34324,0x1e461e469b486844,0x64b62e42e34ef0df,0xb63b61e31a3df34b,0x3bef0df3b3b3bb33,0x3e7071737171e30e,0x17371707071de71b,0x5727271717273717,0x4de7a0e790e72757,0xe41beb1beb1e5b1e,0x1a03fe108e11e5b7,0x57571e21e02200fe,0x3e171a0e790e722,0x429e1070702021e,0x70e0a2cc20202042,0xe7277cc727070e07,0xe7a2e721e02e0f2,0x5722770f2df070e0,0x22e0f75750e72277,0x2a0e7fb0e7221e0,0x24b207072e070702,0x2a2cc24200424b,0x202aab4ba2]) KE Lh Li rfl (by decide+kernel)
def M0:=[E::BH::Fv,E::As::Fy,E::As::H::Fl,E::As::H::Fa,E::H4,E::As::Fa,E::0xc0c0c0c000c000c0::Fo,E::H::0xc0c0c0c0ffc0ffc0::EX,E::H::Bg::EX,E::H::X::EX,E::H::Gn,E::H::Bb::EX,E::H::Y::E3,E::H::Y::Fl,E::H::Y::Fa,E::H::Kb,E::H::FG,E::H::IX,E::H::Ja,E::H::Jm,E::H::A::BK::EY,E::H::A::Co::EY,E::H::A::Co::Fh,E::H::HW,E::H::A::Bm::Fh,E::H::A::Ew::EY,E::H::A::Hg,E::H::GV,E::H::A::HH,E::H::A::0xeac0eac0eac0eac0::EY,E::H::Ky,E::F1,E::HF,E::GL,E::H::A::Kx,E::H::A::BM::EY,E::H::Hi,JZ,E::H::HX,E::H::Iv,[E,H,A,J,Av,D,G,F],GC,[E,H,A,J,D,G,F,Z],E::H::A::J6,E::H::A::J::FT,E::H::A::EC::EY,E::H::A::AF::EY,E::H::Kg,[E,H,A,C,BO,D,G,F],E::H::Gw,E::H::J2,E::H::A::F3,E::H::A::C::IV,E::H::Hs,E::H::J8,E::H::Jd,E::H::GF,E::H::A::C::EP::Fs,E::H::FU,E::H::Id,E::H::A::Ga,E::H::A::Ic,[E,H,A,C,D,G,F,DF],E::H::Ia,E::H::A::GY,E::H::FW,E::H::Ii,E::H::GE,E::Gf,E::H::A::Kh,E::H::A::CV::Fh,E::H::A::H6,E::H::A::FP,E::H::A::Dw::Fh,E::H::A::Aa::H2,I9,E::H::A::IV,E::H::GP,E::H::Hg,Kf,E::H::Kx,E::H::Hl,E::H::F3,E::H::C::IV,E::H::C::Aa::Jc,E::0xc0c0c0c0ccc0ccc0::EX,E::Ek::EX,E::Bp::Fl,E::An::Ft,FE,E::An::Fl,E::An::FY,E::An::A::Fb,E::El::EX,E::Bg::Ff,E::Bg::EZ,E::CJ::X::EX,E::CJ::Gn,E::0xc8c0c8c0c8c0c8c0::EX,E::X::Hp,E::X::Ka,E::X::Ff,E::X::EZ,E::X::Hn,E::X::E8,E::CK::EX,E::Bb::EX,E::CL::Gc,E::Y::FG,E::Y::Gc,E::Y::Jn,E::Y::GV,E::Y::A::IZ,E::Y::FU,E::Y::Fa,E::Y::Ii,E::Y::GE,E::0xcc00cc00fcf0fcf0::EX,E::0xcccccccc0c000c00::EX,E::Ak::Ff,E::IT,E::Ak::Fk,E::J7,E::BJ::FW,E::Aq::Ff,E::Aq::EZ,E::Aq::GF,[E,Aq,A,C,CZ,D,G,F],E::Jk,E::A::Es::EY,E::A::0xce0ace0ace0ace0a::EY,E::A::BK::E8,[E,A,Ay,C,D,F,AC],E::A::Dp::Hg,E::A::Dp::EY,E::A::Bf::Ge,E::A::Bf::E8,E::A::Ew::EY,E::A::Cp::E8,E::A::0xe000e000e000e000::AL::EY,E::A::0xe0c0e0c0e0c0e0c0::EY,E::A::AL::Hn,E::A::AL::Ge,E::A::AL::E8,E::A::AL::Fb,E::A::0xe0eee0eee0eee0ee::EY,E::A::HH,E::A::0xeca0eca0eca0eca0::EY,E::A::Bh::E8,E::A::0xecfcecfcecfcecfc::EY,E::A::Ap::HA,E::A::0xf000f000c000c000::IZ,E::A::J::AF::EY,E::A::J::IZ,E::A::J::Ao::Fh,[E,A,J,C,Av,I,F],[E,A,J,C,Aa,I,F],E::IJ,[E,A,J,C,I,F,Ah],[E,A,J,C,I,F,Aw],E::A::J::C::IK,E::A::J::Ga,E::Iv,E::A::J::F9,[E,A,J,C,D,G,A1],E::A::J::B3::Fh,E::A::Ez::EY,E::A::0xf0f0f0f030003000::EY,E::A::AF::E8,[E,A,AF,C,D,G,Z],[E,A,AF,C,D,EU,F],E::A::Du::EY,E::A::Du::GY,E::A::Ao::Ho,E::Hf,E::A::Ao::F8,[E,A,Ao,C,CY,D,G,F],E::A::Ao::Js,E::A::Ao::Fb,[E,A,Ao,D,G,F,Cb],E::A::Dv::E9,E::A::C::0xf0f0f0f0f3f0f3f0::Jc,E::A::C::B2::H2,E::A::C::0xf0fff0ffc0ccc0cc::Fh,E::A::C::EE::Fh,E::A::C::B3::H2,E::A::C::Bc::IK,E::A::C::CT::Jc,E::A::C::EF::Fh,E::A::C::CV::H2,E::A::C::IQ,E::A::C::IP,[E,A,C,Av,Ai,D,G,F],[E,A,C,Cr,Aa,I,F],E::Ih,E::A::C::Ai::FT,E::A::C::0xfcfcfcfcccfcccfc::Fh,[E,A,C,Aa,I,D,F,Z],E::A::C::IV,[E,A,C,Aa,D,G,F,A2],[E,A,C,I,CZ,F,Aw],E::Ib,[E,A,C,I,D,F,AC],E::J8,[E,A,C,I,D,F,Cb],E::A::Ji,[E,A,C,I,D,A1],HR,[E,A,C,D,G,F,0xffffffff0ccc0ccc],[E,A,C,D,G,F,0xffffffff30f030f0],[E,A,C,D,G,F,0xffffffffc0ccc0cc],[E,A,C,D,G,F,0xffffffffc0f0c0f0],[E,A,C,D,G,F,0xffffffffcfcccfcc],[E,A,C,D,G,F,0xfffffffffcccfccc],[E,A,C,D,G,AH,Z],[E,A,C,D,G,C0,Z],[E,A,C,D,G,AC,Z],[E,A,C,D,G,AC,Ah],[E,A,C,D,G,BA,Z],[E,A,C,D,G,BA,Ah],[E,A,C,D,G,BA,Aw],[E,A,C,D,AG,F,AC],AW::Fo,Af::Fo,Af::Hp,Af::FG,Af::Ja,Af::Ff,Af::Fz,J9,Af::A::C::Dx::Fh,As::Fy,H4,H::X::E3,G8,H::Y::E3,H::A::AL::Fp,H::A::0xea00ea00ea00ea00::Fp,H::A::0xeaaaeaaaeaaaeaaa::EY,H::Ky,H::A::HU,H::A::K::Ho,HF,Fy,H::GN,H::A::K::E9,H::A::K::C::FT,GL,H::Ha,H::K::Ho,Bg::Ft,Y::E3,FX,Aq::A::AU::C::FT,Ky,A::K::Ho]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Qa:LevelN true KA 8 M0:=levelStep_fast (nl:=880) (nx:=Lj) (decHints KN 17486 [0x20d3e7070e0770e0,0xe7a2e722770e21e0,0xd75752e75070e00,0xe72257571e21e022,0x22e077077a0e7ab0,0xcccc220020707020,0x2a3df0d42aababa2,0xb1a2cc2020240420,0x3df0b292df0b0b1e,0xe4042df3f62df38,0x3f5b1c1eb21bfc1c,0x1c2b2eb24142df34,0xf43f0b1c0b8dec5b,0x92df754df8c0c243,0x8dd0f7b7b242df83,0xc131c310b17b0b0b,0xc1c483df1c30b31f,0x1c0e0b1c072df6d1,0x1d1d6b6b666b0bcd,0xe4fdfc1cec1cec6b,0xb3b4b0d0d4b1cfc2,0xc01b01b1c1b3bdbd,0x21d1d22002045b21,0xdb2b1c1c7bec1c7b,0x41c4db8c8d2bdb8d,0xd8d7b7b942df8d1c,0xba99afb22f22ffb8,0x1b01b8dd7f9b7b7,0x28d8d1b01b20b0b,0xbeb10b0b1d21d202,0xb0b3b0b0b10b10c0,0xe27bec0b10f0bec3,0xb000b1e21b1b0b0,0xb4c20b0e50b23c2,0x9b60b0e21b0ba07b,0xb0b20b6b24c20b0b,0xb6b0e20b0b29b0b7,0xf6bec3b6b3b6b660,0xe27beceb1eb13b10,0x6b229b9b0e21b1b0,0xb10019b7b7b9b26b,0xb00b255220020110,0x7b6b6b0e21b1b2a7,0x72e173e10c0c117b,0x1e51e4173e1ab0e1,0x20174e12babab2b,0x1470e17ab7a1e520,0xc0c3e130c115451,0xb173e10c2e10c2e1,0x3bdbdb3b1e51b331,0xca1e520020173e1,0xc1bfb2df170e1a0c,0x2b0c0c2b1e51b1c1,0xe158a3df5117a3df,0xc03fe10c6e130c1,0x31c1b1b1fb2df1e1,0xc3b2b5e51b1b31c,0x2df3e13b2bdb0cdb,0xc2b1e51b1c1c1bfb,0x155e19a3df12b0c0,0xb1c1b1e5aa3df52e,0x30f464df111e52b1,0x4df1e10c464df3e1,0x73e18c115164e156,0x8c8c2b1e51b441b1,0xa1e520020178e12b,0x11ba3df70e1a8c8c,0xeb13445ca3df8c15,0x11c172df583dfeb1,0x301b410112fc3713,0x9b5b31315b7b1eb4,0x1df020241ab336b8,0x2b888d6a2df5c0c2,0x401027b7ba87b8d8,0xb10f492df43bec3b,0x219b20b2eceb1213,0x7b20021b1210e21,0x120b22a99a4e209b,0xe5223c22002e20e,0x4e201b20e02a4c22,0xe2bacac2b2b3e27b,0x90baa0b4e2b12b11,0x6a3dfaa2b2b12b19,0xafbadadfb153df88,0xba2b95f3df90b3df,0x23c0b2b0e1a0e0b2,0xe2ba011a2552200,0x6b6b666b0c2df0ba,0xbea3df1e2b6b1d1d,0xb2e1dffa3dfad2b2,0x2b12b0b2b2bac2b0,0x62b0b2b2b0b2b12b,0x90b12b12b0b8e2b6,0xb60b2b0c2df0b12b,0xbfb6b0b6bfb0b60,0xb2b2b90b94b3df2b,0x62b2b0b12b12b2b0,0x60b61b3df0b6e2b6,0xbc11df0b2b2b0b2b,0x3b3df6b2b0b2b0b2,0xb62b62b63e1df6b6,0x17002e7acac771e2,0xdf0532df02b0e710,0x1e0a99a1e23e0932,0xb0a0a02024e02b,0xe011a05023e00e1,0x2e73bec7700aa22,0x23e01b01b01b7101,0x21e01b1e0a99a1e,0xa0a05022e0110ba,0x30f764df1100220e,0x1ea1e51e01000fe1,0x5052e0100e104e1,0xf61100a151100a0a,0xe51e01002fe1694d,0x102e106e12b67b61,0x7b0a055004c53e0,0x1616151510114c01,0x1011641864df4100,0x4121510101010101,0x67b625523e03e141,0x1f506fe00e10e07b,0x794df6115252ce04,0x6a61e51e01002fe1,0x3e0102e151e05e1a,0x10100a0a055004c5,0x64df710016161515,0x101010110117719,0x1e04e17171215101,0x57e00e1a6a62552,0xb445252ce041f5ee,0xb6641416013e40c6,0x6b6b22440e232241,0x410c401ac6b0c6b2,0x10010110b21b4201,0x46b6b2246b4a2552,0x1700730e730c374,0x1e23e01b01b01b71,0xa02024e01b1e01ea,0x50210010110b0a0,0x130b1100220e0a0a,0x20020109e10c0b5e,0x7e1a0bdb0b20bcc2,0xbeb0b25522002100,0xeb11660b10b112a0,0x2e10ceb11eb7e1eb,0xccc220020103e1eb,0x2df108e1aacaca2c,0x2df8af8afda3df3c,0xacac2b4bbbbb4bcf,0xeba255220021e12b,0x1bb6b3dfcc112aac,0x160e10c6b5e136b1,0x3b26b6b22332123e,0x21e124e13b6b5c,0x6b112a6b1ca25522,0x13116b1c4b6b4b6b,0xff1df1c0b0b1eb0e,0x3df11fc37331c10b,0x11204eb21042dfad,0x892df10b17b3df10,0x3df683df10b8a2df,0xb1c372df6d11c88,0x6b6b666b0bfc1c0e,0xe11cec1cec6b1d1d,0xcbcfc331c70e31c1,0xa3df1c7a3df3b3bb,0x41c27fcfc71e109,0x7bec1c7b25522002,0xc8b3dffc1cbbbb11,0x992df4e73df641c1,0xf783df4b3639a2df,0x2df272df4b1c983d,0xb6002df1c0e61c47,0xec6b666b6b80f1c6,0xf4b2e44b4b1cec1c,0xdf0e31c1c4b80f80,0x5c5c3b253df1cc43,0x50aa3df1c8a3df3b,0xf80f44b4b44b4b0,0xf1c20556af2df1c8,0xf7bec1c7b2002280,0xb3df1c7b3df80f80,0xe1ec80fbbbb1c1c8,0x4142e1eb17171eb2,0xf1e1eb1eb1eb1eb1,0xe12b2be23df1223d,0xeba255220022e171,0xebeb1144bb114aab,0x1ea1e21e01003fe1,0xa0a02022e0102e1,0xa0a05021e0102e1,0xce131c1100a12110,0xe03e11ea1e21e010,0xa0a05021e01e121,0x431c3420e0202110,0x7b2241c040e0430e,0xe01e2004b04b04b4,0x4b003b7b7b3b2022,0x2020506002004b00,0x200e207b07b2e0,0x4df37b3df5b62202,0xa92df5b4ba94dff6,0xf4b224b4b36aa2df,0xf624c4b4c4c2063d,0xef1df5bb3df5c83d,0x24c4b4c4b2663df6,0x20e583f4b9b3df4b,0x8b24c2365d5d6c62,0xf9b6224c64c6b2e2,0x83fa5f6014dfab3d,0xcd3df4c4c3df229b,0xaf56cf55254c24c2,0xdf283f24c24c1e21,0xe54c226c6c62091,0x254c64c5224c24c2,0x2b1df6eb3df583f6,0x134c4c24c4c283f5,0xb89b5b37335b1eb1,0x22b1142dfab2b330,0xb3b1dfec12b2eb2,0xba2df5c9b3df10b1,0xb0b8d8a888d8c0c,0x12df242dfdd3df9b,0x20b0ba2f7b066f29,0x1c1e11c1ab3df101,0xc111c1162e11b0e1,0xb551b331c1470e31,0xdf71b1e3df1b73b3,0x14210119a3df17a3,0x151510122b1b550e,0x55bb3df51b1ec17b,0xf074df8b3dfd73df,0xdfe53dfb92dff82d,0xfd62df22183df083,0x21e4c221e4c2163d,0xcf83fe4fcb3df83f,0xc5d5d6c6c29d1af6,0xdf83f21e4c24c236,0x3d3df2283f17fdb3,0x24c24c224c24c24c,0xc24c0e2191df283f,0x4c24c4c24c24c224,0xf0f7b17b1f0f1c4c,0xb110e7b17b1f0f1c,0x5b5b77f331c70e3a,0xf7f0f0b1c0bdafec,0xf0f291dfec777f77,0xbb1122b01c0f0f2b,0xdf77f1cf0f21c2bb,0x1525202021c1ccb3,0xff0fd92df274df1,0x2df1c11c1a2fa2ff,0x8d0fa0e8d0f9cf91,0xbe2f7b0b4d4da2f8,0xe2faa2fa2fa0e7b0,0xfa2f010e2f391df,0xfd0f7b0a2f2adadd,0x202d0fd0fdb3dfa2,0xe1374df0b0b52520,0x66fa0e866f6e11b1,0x1ba17b9b9b551b88,0x11011e2fa1b2e3df,0x5eb3df51b11baa55,0x3b0b10b511501125,0xb2b0b10f0b5b3b0b,0xb1b0b0b1b0b11b12,0x200e28b0b0b9b0b0,0x8b20b0b9b60b0e20,0xb00b9b990b20b1b2,0x20b0b201b0b1b1b0,0x4c20b0e50b22111e,0x60b1b0b1b22101b1,0xab0b2b42f0bdb0b6,0xbab0b0b1eb1a2b0b,0xba0b0ba0baab0ba,0xb60b60e0b10b199,0x814df90b0bfb0b6b,0x3c0ba10b10baa0b9,0xe0ba12df0baa0ba1,0x4c20b0e50b220020,0xb6b0b60b60b10a1,0xdbab0b66a0ba0b6b,0xdb0babab42f474df,0x667b0baa0b1eaaba,0xeaabaa6b1d1d6b7b,0xb1a10b0baa12df1,0xb6b0b60b60b00b9,0xaa90b92c3dfa0b6b,0x6ea66a00b0ea1a0b,0x41f5aa0b260b620b,0x67b7ba0ba0baa50b,0xbfd71ea6a6a67b7b,0x6bca2df6b7b94df6,0xeb1eb16d0df6d0df,0xcccc220023e01b1b,0x1b1b0a6b424dfa2,0x1b623f66b011b160,0xc22101016c6b0b1b,0xc3dfa25521001ccc,0xb6b3c3df6b6ba6bc,0x2c4b431c346b23f6,0xb560e540e4b1c4b3,0x45454551c4b661b1,0xb0e31c5b5b1b1b5b,0xe53b5c5c3b1b5b1,0x5050aa3df58a3df4,0xe51b1c1b1bfe2df,0x25ec55bb3df1b51b,0x7b56c0504c2551b5,0x74df771b1b0e5ec5,0x12e7002e7c94df5,0x21e01b01b0e01b71,0x6e07cf1b0e01ea1e,0x1016c00b0a0a0202,0x10011ea1e22e0100,0x4c3df200a0a0502,0x2e4d94df674df440,0xe052240044554400,0x1e2f23df0323df0,0x22e05501e7b2022e,0xb1b0e0dd0df1e020,0xe020552520507b07,0x4c0e020257b57b2,0xc220507b07b06c0e,0xa2ba29fa133df2ba,0xb1dfa0101991df2b,0xbaf13cc9f3c10105,0xb4b32c20f431c341,0x7b420f1c20f7b4b7,0xdf5b444b4b0e7b4,0xe31c5b5bda0dfda,0x9b9bec31f5bd43df,0x1c10f1c69b8819f8,0x4b410f1c20f33633,0xc1cda0dfda0df44b,0x20f1c20f491dfec7,0xdfda0df20f1c01c0,0xccb3df1c9b3dfda0,0xbb56564b1dfec1c1,0x20f21c2ecda0dfbb,0x874df5c20f440202,0xcda2df0a2df20f5c,0x1c463f63f20f20f5,0xb7b522dfb12df1c4,0xd0f8dfb63f63ffb7,0x6353df8de43df0e8,0x7b9b0e7b886c1f7b,0xf63f7bb12dffd3df,0x1dfc1fbf2dfd0f63,0xdf63f63f050c1f59,0xfd0fdb3dfd0fab3,0x63fd0fb2f5050e6d,0x6020263f263f2c1f,0x2202e43b974df446,0xc63df0400a93df04,0x22e01e20e0c12df,0xdf0c53df9b889b2,0xb0e0200c12df009b,0x2500600200e21e07,0xb4b07b1e02000e20,0x4b3b0e4b3ba74df3,0x7b554b5541b1b50e,0xb0e1b0e866f2e1b5,0xb7b0e57b57b9b889,0xb5050c1f1b66f1b1,0xe57b0e5eb3df1b51,0x504c521b5521b1b3,0x88dea2dfdb566c50,0x12d0f07b96b8d8a8,0x1a110c2bbe1dbac1,0x9dc3dfa1e51b881b,0xb090aa0b2ba2b0e,0xdf2b2ba0e10e2b99,0x3df2b00b01e2b691,0x256c3df3e1511fb,0x12de13b61e11e502,0xb9b60e9661e52662,0x9b66990b090a60b9,0xe1651120602b20e1,0x3e50200e2562e161,0xbab7dbb74dfdb711,0xa1eb1aab77a2bdba,0xa2cccc2200200a2b,0x1aa0b0ea0e9ec3df,0xe02ba01a1990b19,0xa0ba0bcccc221a1a,0x2007b7ba10b1aa0b,0xdf3b7005250e2020,0xbaab3babab73bc74,0x200200a1ba1eb1aa,0xa0e9fc3dfa2cccc2,0x90b99cc3dfaa0b0e,0x20a0a0e01ba00ea9,0x10b1aa0ba1bcccc2,0x2acc0200e27b7b1a,0xdf65bdb6db600525,0xf0d3dfb7fb7f6fa2,0x60e21b6eb161fb0d,0xf7b60e96626dd226,0x6990b090a60bfb0d,0x4c220602b26626c6,0x2661610b1a60b0e6,0xb2252524c4c0200e,0xa2df5bdbd74dfdb5,0xb143f43fdb0b2df2,0xe8d0f0e21b1beb1e,0x7b0b2dddd28b24c0,0xcd0f0b7b990b9d7f,0xb1b2a7ba090993c6,0x6f0d7f791dfd7f21,0xc1010e0b4c4c220d,0x2521d1d0200e24c4,0x2e43be74df44225,0xd28b04c5e01b4101,0x3e06c00ba99a2ddd,0x4c4c8e01b002b02b,0x50027b4c5e01010b,0xf5b3bf74df3b5b02,0xf0f2b2b3bb1f3a2d,0xe21b1beb1eb1f0f,0xdddd28b24c0e866f,0xb9b990b99b9b0b2,0x7ba0909966f6c66f,0xf891dfe2f21b1b2a,0xb4c4c220d6f05b3d,0xce2f0b7b0be2f7b0,0x101224c4c7b1016,0x4df1e12252521d1d,0x4fe1a84df6e1cb08,0x84845b1b171e18c0,0x8c98c3b2b5e55b1b,0x1e5747473e12b2b9,0xc3df12b7ab72b2b,0x1e57c3df52e155e1,0x84df1e11e541b41b,0x21e022100efe1cb1,0x98c98caa221ecc1e,0x2ba02022e03e1aa,0xf22e1cc5e1212b0a,0x20204e1df208c3d,0x4df284df1e1a2cc2,0xc04fe1b84df6e1e9,0x4845b4a3df171e18,0x1f2d5b4b5bf43df8,0xc2b2b5b4b11f2d1,0x747473e12b2b98c9,0x2b7ab72b2b72d74b,0x4b2e12d5e11c3df1,0x2b45e1df2d49c3df,0xf0e12b4b2d2b48c4,0xdf0afe1411df384d,0xa1e51b7b7b1b19e2,0xa1e51ea02e1a9a9a,0xe57b52e155e1211e,0x3e130c0e11e51ea1,0x613df1e1ab02fe17,0x12babab2b1e51e41,0xe1211e71e51e702e,0x1e51e41e5452e155,0xc84df5e1484df0e1,0x441b171e18c03fe1,0xb2b8c8c2b2b1e51b,0xdf4211df74103e12,0x1217ab72b1e57211,0xb1e52d3df52e155e,0x7584df771e541b41,0x1e71e25e072e00e,0xe0a1f0d13df007cf,0xa2e02ae01ea1e21,0x3d3df24e051e013e,0xfe1684df111e26e0,0x7b7b2b1e53e01209,0xe155e101ae02e12b,0xe4784df441e57e02,0x501e41e03e25e00,0x1e2233df0423df0,0x2ce024e01e7b22e,0x11e03e2057e04c1e,0x523df09fe1884df1,0x11ea1e51e0333df1,0xe02e155e1019e010,0xb1eb1ab984df1e57,0xa633dfa723dfa2be,0xdaa7b01014ea27fa,0x202027b7b1a10eaa,0xb2b7ac2b727fa525,0x20b72b77100170,0x2df2ba72b7272b22,0xbcc0e20020e02b63,0x100ba90b92b0b220,0x20a0a02022e012b,0x2a0b2b0b20b2b220,0x20206e1df206d3df,0xdf730c3eb7a22b20,0x71b77100173eb4a2,0xa7eb727eb22002eb,0xcc1e200220e00e1b,0x6badb6bdb0ca22cc,0xa0a02022e011b10,0x2cc1bcc1b0e20022,0x204c204c2a6b1ba,0xb5e1eb0e1a2cc202,0x3c2df4e1eb02fe1e,0x53df8af8af5a3df1,0xbacac2b4bbbbb4b0,0x2bebeb2b5eeb3e12,0x4b2e1bb5e18d3df1,0xcac2b4b0ebb9d3df,0xeb0e12b4bbb2b2ba,0xbcc22002100ffe1,0x21e03e1a0bac0b2,0xbd3df29e10a0a02,0xdf7a2cc202020bb2,0xb5a2df7d84dfad3,0x763df0b71e3df1b7,0x727cc22002710017,0x200220e1b0e0a7ab,0xbdd3df0b20bcc0e,0x227cf11b0104c0ba,0xb2cc0bcc1b0e200,0xa6b1df0b2e3df1b,0xf4c4c20a0a02021e,0x202024c04c20cd3d,0x64b4e84df4b6a2cc,0xb41b1b255004b2e5,0x50e04b44b4200221,0x261b2933df5823df,0xd3df61b20dd0df02,0xe5000e51b4e57b6f,0x50505005001b5504,0x21b1b21b1b20e50,0xaa2b12b10e2bac02,0xba0bc33df2ba23df,0xb1010e0b2b2b0ea0,0x262ffd3df12b10e2,0x1e7ac0b0b5252020,0x23df00eb07101010,0xe02b02baad33df0b,0xa01010100baa220,0xa50024e01013c1e,0x52209b09b2217fe1,0xe1a9b99b09ba9b5e,0x12129b29b1e51e23,0xe59b29b21e59b59e,0x182df1733b33b171,0xb771b0e700730b1,0xba79b7273b22002,0x21e0220e011b1e01,0x99ba0b2250b5cc1e,0x23e01b000baa90b,0xc1b0e200220a0a02,0x2aa0b9ba0b2cc0bc,0xa29b2020209b209b,0x12b3e1eb2e13eb11,0xd0d5b5b335b3e12b,0x6a990bf99ba2b5b0,0x1122b23363322b2b,0xe2bbbf2bbbbb5b5b,0x2bb1c3e122b0eb00,0x7131c30e15252020,0x17a71c070e0731,0x10e0111b3e0110b1,0x1b00b1e01ea1e201,0x220e0a0a02022e0,0xb1bf73df004e3df2,0x4e3df283dff53df1,0xbd83df263dfe62df,0xd0df3e8b863df1b1,0x6c3d0dff7f5e3df3,0x8b52e8b1b36c5d1b,0x1b361df1b3d0df0e,0x4c2df1b8e3df1b6c,0xdf3d0df3e8b5c2df,0xe8b3d0dfb91df6e3,0xb1b7b1df1b3d0df3,0x10ea7a7aa31313e8,0xd0d5b5b115b77133,0x99461df99baab5b0,0xb330b331b2b2b0ba,0xb0ab00eab771b2b1,0xb8b1dfab2d2d5b5,0x5e3df31f1c1b0b1b,0xe7cc2cc202021c1c,0xd63df0700b93df04,0x3c00ba99a1e27e0,0x223e0a0e01b01b3e,0x3e06e3df201b000b,0x71e29e01e70a2002,0xa1f01b010e0101e,0xe0207fe01ea1e21e,0x1e11e26e08e3df24,0xe52204042215fe14,0x51e23e1449494a45,0x1e5459e12124241e,0xe142e14111e54242,0x22411b1f4e10c5b1,0x21e1214007334337,0x474744889b1e5200,0xe141e147342df5b,0x14112b5bb1f5b1e5,0x400e4559e3df5415,0x2c0e4556e4342c1e,0x35356c40e551f9e4,0x4424242c0e42404,0x484849b48b244043,0x55b8e42c2e41e50e,0x5ec54459e3df451b,0x2c5b2c2c5b1e551f,0x3e311b10e311e42c,0x33b3572df6d2e36d,0x1b31b4111b0e300e,0xb2333b1b3b1b1b55,0x21b1b2231b1e3245,0xb1e1b1e31e1b1e3b,0xe311b12e310e31e3,0x1b4e33bbe3572df3,0x1b31b31b1b11b10e,0xe1b3b2e1b51b50e,0x1b21b1b3e31e1b3b,0xe35e1b1e31e3b20e,0x314fe1331e11e1b7,0x93ba3b5e5330300e,0xb3e53e33e1a3b93b,0x1e57e39e13123b23,0xe31410e313400e30,0x31011e343672df42,0xe03307403313100,0xe3a88a21b1b2231b,0x41b4551b374111b0,0x1b370e341b41b41b,0xf3e343b43b41b41b,0xe311b11e3133672d,0x1b130331014e33bc,0x21b1b30300e3441b,0xb141b1b1e3b20e1b,0xb541b1b31b31b411,0xb41b1b3b40e1b451,0x11e1b7e35e1b1e33,0x34e1333e132e1331,0x4df1bbe3df221b11,0x1217a3df0070e482,0x9b1e5231b030331e,0xee3df1b70e1b9b88,0xb1b7542df1b442df,0x32e19a3df17a3df1,0x1e50e131e3b1e51e,0x3b1513113b1b3b1b,0x72df06e3ae3df531,0xe3872df772df6e37,0xa3df4e33b3e3d2f7,0x1ed2f21b041e56c8,0x713df303301e321b,0xb3b83b83b9b3b8b3,0xf41e5aa3df8a3df9,0xb40ed2f41b1b7c2d,0xbef2df3df2df6e31,0x1b51b3b40e3b43b3,0x53b53b1e3ae3df35,0x3b3b1bd2f3b1b353,0x7fe1334e13111e3,0xf1df1bde3df0e1b3,0xe31e19a3df11b1bb,0x51e1311e3b1e51b2,0xe13b0e1b3b0e1b5e,0x331e13b2e150e131,0xf1e31e56e3ce3df5,0x33b3e3d2f6e3872d,0x1b7c2df55aa3df1e,0x813df2e31bd2fd2f,0xce3df351b51b1e3b,0x3b1b35353b53b1e3,0xe312e33b3b1bd2f,0x331bae3972df3e31,0x1b1303303113e33b,0x31310e3071711b8b,0xa1b25b51b51b25b3,0x371b71ba1b91b91b,0xb73b5b71b75b5b3e,0xe1b5b1b1b5b1e373,0x31b6e3fe3df1b331,0x1330f1e11b5b1b5b,0x152e130fae130f5e,0x40421b01fe18c5e,0xb98c98ca2b5e521b,0xb72b1e574743e1a2,0x1b1e51f3df59e17a,0xb10c1beb11e541b4,0x4df094df5c5b1b11,0x5f5c5bb72df5b19,0xe1b111b0e808805f,0x1b1b288a99a1b551,0x1b0e21b8f2f8f2f2,0xb1b881b1b288221b,0x3df3737db2bdb2b1,0x29207b022b27b2f,0xbaa7b2b2bd3f8808,0xa88a99a7bad7bf,0xcc0e2d3f0e07b29b,0x71f8a7b6b08802cc,0x1eb17b7b887b6ba8,0xc72df73294df371b,0x1211021b27b05f34,0x1baa1b111b880801,0x20a9b088a99a1b55,0x21b1b0e21b0e07b,0x81b1ba88a1b1b088,0x4476b3721011b1b8,0x10110220e0476b73,0x2022e00e1020e01,0x88a1e24e028e0202,0x303310100aa2200a,0x110220e0340e342e,0x22e00e1020e0110,0xa1e24e028e020202,0x2003b3b2200a88,0x21e0220e04437372,0x2022e020e020e01,0x88a1e24e028e0202,0x81b1eb100882200a,0x111b88383734877b,0x8289981b551b8a1b,0x1ba0e80802920902,0x80a1b80807b87b1b,0x2b881b2820202880,0x2b8d883737db2bdb,0x987b4d7bfb8a7b2b,0xe808019209028289,0x7b0801b87b7b6ba0,0xcc282020288a0808,0x7441417cb0e41788,0x7474787474774747,0xb40e84b0df478474,0x4545b40e74414145,0x7470e498985b0e45,0x7447475b4770e80e,0x1b881b1e5b488478,0x105b885b2e844844,0x1e047471e02010e0,0x101021e047871e2,0x20e020e020e023e,0x7e0a88a1e29e02be,0xe41e03010e0101e2,0x9b6e04882e41e01,0x20e050e028e0101,0xb1e1b9e01b8e0101,0x2b2b881b7e01b882,0x2b222b32b12b32b1,0xb92b22b2b228822e,0xb12ba2b0e92b2b92,0x208302b8229b2b12,0xa2b2252b52b0e22b,0xfb3e22b22b021219,0x288220e922bfb0e2,0x71f22b992b22b2b2,0x12b2928292271f22,0xb3e2bacac2b2b313,0x221e2b002b22a0b0,0x220020b112b10b2b,0x642dfad3f0112255,0xb2b1b3df0bea3dfa,0xadfb2b2b1e86b6b0,0xb96f3df9d3fafbad,0xe2b4d2b882b2ba2,0x1f71f3f3dfd3f71f,0xb7d35c47d35c47d7,0xcfb5c7d5c7d5c7b7,0xc885cfb34f7d34f5,0xb0df7b84f3df87b5,0x7d57d07b9b7b0e89,0x34f7d34f34f2fb9b,0x1f083071f827d2fb,0xe89b7b8b2213df7,0x7b3b3dffa3df07b5,0x34f7bfb9c2df7b7d,0xff2df7b871f87b7b,0xfb34f7dfb7b1e87b,0xb7d71f883f3df71f,0x87b71f34f4d7b887,0xb12b1e834f7b834f,0xe2bac0e2b12b10e2,0x2b9b2b0e95e2b885,0x2b994e2b882b3b0e,0xfbab882f3df3e2b7,0xb2b992bfb401dfab,0x3dffb2b993e2b882,0x92b8998878f4d84f,0x3394df3db143f2b9,0x43f3db1e72df143f,0x82db43fdb43fdb22,0xb99db2540dfdb228,0x17b1d7f6cd7f0e9d,0xdf20830f2f82207b,0x40df5540df0e2db0,0x3df00e299a7b2255,0x20e927b6e28cf25b,0x2540df540df22882,0x2f2f22f2f27b997b,0xbdb3b5b7b2928292,0x9db3bb1ff72df5b3,0x827b9b9b66f99db9,0x2fbfb28b2db0df1e,0xdf03e299b9db0df,0x9e01df22e921e9db,0x98290e2887b99f2f,0x494df1122fb292fb,0xf221b3e10c1b5e13,0xa9b9b7b9b9baf3d,0x30f2f21e121e2f0,0xba1b00b821e5221b,0x2df1b742dfcf3df1,0x50e10e81e1e2fa84,0xb17b151811a99a1e,0xf35c44b559f3df51,0xc2cd72df44b3594d,0x4b5c4b4b7b4b4b35,0xe5f4be5f4b1b4b55,0xe57b884b1b881b1b,0xf21b07b1e56cc1f0,0x30f2f821b21b1ee5,0x9b7b8b2f03df1b08,0x1b7b1e5c1f07b1e8,0x8f2f81b1b0ee5f7b,0x1b7b1e87b003df1b,0xf2f859f3df1b51b5,0xb8e5f81b1e5857b5,0xb3b5c3b4b1e8c1f7,0x54b1b1b4b4b3b0e4,0x81b2e81e1b3e54b5,0x81b1b55057b1e81b,0x3e580e57b3e5881b,0xbf3df581b551b1b8,0x13b5c1158f2f5855,0x202a02e8221b00fe,0x1129921e5221b1e8,0x50e183e199a3e81b,0x955bf3df5889981e,0x3e21e432e042e09,0xe06d3df1e048841e,0x20e050e09b00800f,0x20080e09b8e020e0,0x207b887b1e0201e,0xb11babaaab1e03e2,0x1b882e1b31b11b31,0xb08180a11ba88a2e,0xa1ba1ba881ba1ba1,0xb0a1a11b8b1ba88a,0xb51b21b21b181821,0x81b0a9898aa21b51,0x3df0e1ba88a2e1b8,0x8f2f881b81b1b8df,0x10e012e0a88a81b,0x74475b471e047473,0x1fe010e010e0474,0x20e01012e010102,0x5b3e090e0a0e050e,0x401e5b7e01e1b1e,0xe03e2455432e042e,0xc9e022e054e01e41,0x4e020e020e030e06,0x20080e09b08b2e03,0x5057b57b1e020525,0x27cc270071e03e20,0xa7fba72002ab7ab7,0xa0202aa77fba77a,0xaa00aa00a00a2e0a,0x7b2007b2cc2cc200,0x2aa225a22aa2cca2,0xafba51eafb1ea200,0x3e02200220020025,0xe700730e730c377,0x23e06b4e00c6b0,0xe01ea1e23e0101ba,0xe0a0a02024e01b0,0xc3eb17700700aa22,0xb7730b17a2df1730,0xb727eb220020b771,0xb0011b0010ba7e,0x1e0a0a02023e01b0,0x250b5cc22121e012,0x22aa90b90ca0b2,0xba0b2cc0bcc1b0e2,0x20204c204c2aa0b1,0x200fe12ae1a2cc20,0x202023e020021e1,0xe120e104e103e102,0x220304df0e2a8e28,0xc4640041e2020220,0x2c46362c2c444b32,0x22c42c5b262c444b,0xb006c62c42c42002,0xe0202004b0060054,0x7b103df00c01df0,0xe22c62c2c221e07b,0x4b8684b9b6221e01,0xf24b222c62c2c29b,0x64b7b6224b00304d,0xc22c2c29c2c24b4b,0x40414422402022c2,0x4221e421e4341414,0x242402140212e424,0x20212140c424246e,0x4225454221204041,0x1b0e24422449494a,0x422421b6b1b6b21b,0x32e0bb2bb242422,0x1e0322e342e32e03,0x2c01fe04b1e01e3,0x9b8e020e020e050e,0x3b1e0201e20080e0,0xe31331e03e20201e,0x230b0e30b3e31210,0x3b2e2326e0202121,0xb0b2e232030300a2,0x3230b3b22333b0b3,0x22e013fe1337e13,0x331e0331010a0a02,0x93ba0b2250b5cc22,0xb2e1cc5e131aa90b,0x20303303304b3313,0xe1332e1331e1a23b,0x11202022e1102df6,0x2320303314e03e30,0x20e109b0b80b2552,0x12120e1011a23b2e,0x133604df2310b10b,0x13102df133131101,0x13131310133210e3,0x3e020020e1022313,0x31e02e302020202,0x3b0b3b0b4e230e03,0xdf2330e23b5e20e1,0x31e2030330330704,0xdf4e3202df7e3003,0x2e300337af3e3202,0x4b0060054b006c6,0x30e07af27af020,0xb221e03b03b203df,0x31e033227af67af6,0x4b29b3b8683b9b63,0xf3604df327af67af,0xb63b3b60e300704d,0x3b27af3b23bb33b3,0xafe1eb3e103033b,0xa1e21e01eb19e010,0x7e01a2e125e1011e,0x202021e01afe11e2,0xe2331e0335e1020,0x9e12290e2a0e2525,0x4e11e20303033033,0x1eb03fe13eb1e1eb,0xa0a02021e01001fe,0xb5eb1e21e0225e10,0x21aa9eb9ebaa225e,0x20904df22e1cc5e1,0x12e0a2cc202020bb,0x1e04471b473010e0,0x10e010e047474747,0xe01012e010103ee0,0xe090e0a0e050e020,0x7e01beb1beb1e5b3,0x4432e042e0401e5b,0xe41e03e20e4f94df,0x9e025e0bd3df1e01,0x8e020e020e050e03,0x1e0201e20080e09b,0xe03e20204b7b4b7b,0xe21e01e73010e016,0x103ee01b1e01e71,0x50e020e01012e01,0x1ea1e23e090e0a0e,0xe327e302331e27e0,0x33b2e322e3302df2,0x2022022002002320,0x233023020200e20,0xe30704df604df0e3,0x23302330f42df50,0xe20e0303b3309b33,0xc270c2db4e21e3bd,0x2020b5c0b45c0b28,0xb00a294e26e02020,0x1b0b80b4e20d4f00,0xf0bdb0b1e20b81e2,0x5c31310bab0b2b42,0xb7ba0b7bb04df0b,0xb320b27b0b19b10b,0xb60e0b00b029230,0x914df90b0bfb0b6b,0xb0300b20b0baa0b9,0x21220b0e50b0e20,0x60b86b0e0b7b60b1,0x70c2db266a04df6b,0x20b45c0b313128c2,0xb30e202020101020,0xb200a294e25e030,0xb10b812551e2030,0xdf227b0b80b4e200,0x2e2db0e2000e2c04,0x8842e20020b45c0b,0x2e0120220020027b,0x3d4f32202020202,0xe0d4f01e298e21e,0x4df0e27b0b80b5e2,0xe31e2020220220d0,0xb8e350e31b2e34b1,0x24df1b5b1e33b331,0x1e5bb3df51b5b1b9,0x22e3ce3df3ae3df3,0x3b5b1b1b5b1f2df3,0x5b3e567f31b1e31e,0x551b1e53531b5b1b,0xb0e31b0e3231e53b,0x5b1b1b5b333b0e39,0x5b2e54e20021b1b,0x24b44b43e235503,0x2520500e5250020,0x3e59d5251e020202,0x23e521e59d0e51e2,0xd9f5509b5502550,0x31f2e3a3f1e33e25,0x5b4e39b0e331f6e3,0xb3df7c5b31f7c31f,0x2df98f4b4bcb3df9,0x3b9b5b31f31f5bbc,0x322e3a3f39bcbf88,0xb5b0d5b31f5b5b0e,0xb5b31f2e3239b885,0x83b9b5b31f4b31f4,0x52e3a3f39b9b1df8,0x2e3233b9b831f85b,0x3b44e200235b331f,0xf25b29b8843e23b4,0xe63df2322030c93d,0xe202022022002002,0xe022020229b2200,0x29b889b6e20209e2,0x22050d04df2c04df,0x1e20205e2952df25,0x3e1b3b4b3b4b200f,0x5b59b889b3e1b1e5,0xbb24df1b1b30e535,0x1e1b1e5eb3df50e1,0x22e59f3df59b889b,0xb59b59b889b4e585,0x9b4e59b0e51b1e59,0x51b2e5251b9b81b8,0x1b389e1db1b115bd,0x82b1fb3dfa9e0dfa,0x9881e50e1800b02b,0x2920902822b81b0e,0x81e181518112b81b,0x20255e04df582e1,0x2ab27db2db2111e5,0x20022020231317b8,0xe2a822995e200121,0xb0e2008a81e2991,0x22f04df2210b10e,0xb2b005250e202020,0x131db8c8d2bdb5cd,0x9cfd0fa942dfa8d3,0xdfb82b8801018e2f,0x9982828998fb4d4,0x4d4d2b0e89b89b09,0x810128280be2f80b,0x52020288014df4d8,0x4e10a4df110b0b52,0x5b5bb1f05fe1cb5b,0xc3df174a42df5b74,0x4882b1e548841e10,0x98985b5b5e51e181,0x55e150e181e12b5b,0xe51e82e5114df55b,0x2204fe1cb25e11,0x2021e01e1210022,0xe298e21e1010202,0xf0e25e120e101e1a,0x1e2020220220214d,0x100200203fe124e1,0x1020205051e03e12,0x101e1a2e23e51e10,0x550414df5255e151,0xa1aa22a1e5020250,0xab228821eab3a1a3,0xa02aa020ea88a2ab,0x81a3a282a6e2aa2a,0xa5a2212080812081,0xad22882aa9802e25,0x14dfad7b2a88a2ad,0xa28282827b27b225,0x1b0b30b1a3a10b2e,0x1b1b661bdb0b1bdb,0xa0baa9ab9a1b1ddb,0x6a0b1ea0b00baa0a,0xb0620b0e9a993ea6,0xaa50b55aa20b2600,0x1aa098b9a910b8b2,0xb1b0b1b0b60b60b,0xb1b67b1baa0e91b9,0x461e7ba99a699867,0x67c5c5c63647b37b,0xdf7c7d0df5cfb5c,0x4df87b7b667bfb7d,0xb7b07b9b67b7b861,0xdf1e7b61e7b6069,0x880e7b67b67b7b7d,0x7d0df7b7b268867b,0x7b68b20e7b6434df,0x89b626307b6068b2,0x4df6fb66b657b068,0x7b7b8688667b66a0,0xb7b87d0df87b7bad,0xdb1adb1ea2b68687,0xdb2bdb882e2ba12b,0xaba3baa9b1eadb2b,0xafba887baab2baab,0xa0e92ba992b2baab,0x1aabfbaababa7b88,0xfb2b88b04df12b99,0xdffb2b992b2bad2b,0x2b8998888f4d8614,0xabaabaa0b1ea2b99,0x67bab0b0eab0ba0b,0xaabaa6b1d1d6b7b6,0xea0b50baa5aa0b0e,0x51dfa0b6ea66a0b1,0xdaa7b6a0b7b6a0bf,0x60b5aa0baa50b8ba,0xbaa0b6b0b6b0b60b,0xb6714dfad7b7baa0,0x41ea6a6a7b67b7,0x1b0b30b143db10b4,0xb4db44004db0b4db,0x32df006c0bdb9941,0x1b2e01b00b009d3,0x1e020b1e0907b01d,0xb21b50b56b20b26,0xb0b6000b11b20e91,0x4f1b1b1e90b1b0b1,0x991b09080d4f1b0d,0xfb200fe04004e47b,0x3e099101b92992fb,0x9fb001b7b95e01b,0x1010b17003e7171,0x732df0e0a3e00b0e,0xaa125521e0932df0,0x21e01ea1e22e02b1,0xc4640040e090a020,0x25c645c5c6364435,0x842002224f424f5c,0x5222df006c67b8,0x224f0200222df006,0x303df00d4f0e024f,0xf624f6b221e0807b,0x6889b6221e01e224,0x2224f624f6b257b8,0xd4f00d04df2c04df,0x64f24f27b8688622,0x40202c1f7b224f82,0xf0400d93df04223e,0x23e080e024e0f63d,0x250a52df1e81e01e,0xa52df3e08800200e,0x747081e02000e202,0x202be02020020e4,0x9982e2022e01023e,0x20099220023e028,0x717120e020020202,0xe01010c07008c03e,0x2df199125527e093,0xe91e21e0d52df0b5,0xe72e0920024e02b1,0x101e71e21e072e01,0xe22e0832dfee0100,0x28e092e027e01ea1,0xe71e21e01e71e01e,0x1e205fe00c073e01,0xe52df0c52df01e9,0x4e709022e01e2de,0xe0073df0700e93df,0x3c00b1e91e27e094,0xb992200101b3e0,0x3e70920023e01b3e,0x5e094e0eb0710101,0x1e010e01012b9922,0xe01013c02b1e91e2,0xe4b0950023e01010,0x1b30e535454b2e51,0x57b54b884b1b884e,0xb82e1b00e5059b2e,0x8ee57b887b1b1b87,0x58b21e51b0e5255,0x2e585059b0e53055,0x21e81b1b81b81b,0x232123212642b62,0x1202022b8842e20,0xc2020202023e0120,0x6862e200210e0123,0xe25252e21e0222b,0x2020220221290e21,0xce1327e122e11e20,0x23e02200226e1b1f,0x50e20afe10202020,0x22022a0e292e252,0x2e54540041e20202,0x21b41b5b230e5354,0x500552c42c42002,0x23500550056c550,0x7b1b00b01df0e02,0xdf20e51b1e51e07b,0xe522e57b1e500414,0x53050e08b21e51b0,0x1b1b22e580e59b0e,0xdf2bbe102021b1b2,0xdf1b89e0df81bb63,0xbe106b02b8d2b9e0,0xa22ba1b0e91ba1e5,0x51b2b2b1b2920902,0x21b21b2b55324df,0x11e7111e52b2b02,0x225e0a4e0eb07101,0xba99a1e21e01012b,0x3e01010e01013c02,0x313e321e30a5002,0x72771e378e317133,0x1e21e30217021727,0x21e3130310e32727,0x30303131e3b2bbeb,0x790e7a7225757221,0x3b26e3624df2d337,0x345e307e341e33b2,0xe50542e5451e343e,0xe50e32e42e31e400,0x51b0e522e51e3531,0xb50e3033038b3535,0xe33e1b3535580e59,0xf00fe135b8e12111,0xe10e3df11d3df1b1,0x2b5e20235b0235b2,0xb55b220afe12b1f2,0xa5b95b95ba5b2255,0xb25b22724df5b5b2,0x4df445b25b242425,0x53542e54542c41a,0xc2e45b1b41b5b435,0x52d3df551f2c42c2,0xb45b50535053534e,0x10f1b44901df0e41,0x522e510fbe5451f4,0x3055058b21e51b0e,0x1b5b2e580e59b0e5,0xe745b45b1b1b5b1b,0x74317137311b71b2,0xe71e3df1b7ab771b,0x47707070ee3df1b0,0x1b1bab71313730e7,0x2171007101824df7,0x1aab1ba21b1b2200,0xb47db73b7555b133,0xe01e51e044924df1,0x5001e43e242e042,0x5e5a1f052e0504fe,0x20e023e051e030e0,0x43e2007b0e07b0e0,0x4963df4924df4400,0x47c428b48b8b2400,0xd3df3d3df4c3df7b,0x2df0822df422df0c,0x7b07b02028b8b0fc,0xdf3005d53f5d53f0,0x7b28b8b2822df422,0x8b027bab1dfb24df,0x28b8b207b07b08b2,0xaab71b73b1a18b8b,0x1baa1b1ea2e3df1b,0x1818a80a0a0cf3df,0x551b18810ea1b0ea,0x11a1109b9baa99aa,0x1b1bb24df1b1b0a0,0x1e01ba1b21b20202,0xe21e03010e0101e7,0x108b02fe01b01e71,0xe01ea1e21e010e0,0x10e050e020e0101,0x430e41e27e01090e,0xe44b47b47b1e44b3,0xb50e4b44b44b0406,0x34331f0e44b45b54,0xfbb4488489b9b443,0x4b44b04033403010,0x2b4402024b24b24b,0x5ea2ba2b12b12baa,0xa2b0ea2ba01012b1,0xfafba887ba1010a0,0xc3caa99a93c0ea22,0x27b7b1a199a1913,0x3b225b29fa525202,0xb0204e21b22b12b1,0xb9b6e210101b1b21,0x921219b9b2299229,0x250e201011e21219,0x1b1e53b4b3b4b225,0x1e53b2e55b55e83e,0x3df51e81b2e81e1b,0x2e8ae589e522e5bf,0x35851e81b2e5251b,0xb554b5c4b7b4b585,0x6e81bfb4bfb4b1b4,0xf3830e8382c8485c,0x1bfb7b1b7b556c3d,0xe89b0df8403df2e8,0x51b51b00e80871f2,0x5585585885e04df8,0x8fb2e82e588059b8,0x280822e8fb820e82,0x25c45c440040e508,0xb2e820022fb4fbfb,0x207b07b30e838487,0x87b0080e0fb27b0,0xfb20088009b80080,0x7b82800f04df22fb,0x28fb250e8587b2e8,0x27b82288227b8288,0x22008b82200200,0xb2e5c7b7b5c0e038,0xd0f30e83846e83ef,0xefb7bfb7b522df7b,0x8c1f8503df2e87b0,0x81efb085808c1f2e,0x1f2e8c1f2e8014df,0x8fb3e8fb8580858c,0x280822e8fb820e82,0xe03e21e51e00e808,0x3032e02c0401e81,0x1e51e0501e503fe,0xe022e0203e205005,0xa4df4408034e08b4,0x42c5b43b55442c42,0xf3b882c448845b2c,0x42c45b4557c3df51,0xf603df481f0df84,0x14df5b51b55b4881,0x1e5853b51f0df851,0x41e82c2c82c85b,0x22c42c5b23b43b44,0xb08c3df3b8842002,0xf002f0df0e020204,0x222c2c20803b703d,0x87b22f0df00214df,0x2c22c8240f2c24b8,0xa24df4400402022c,0x34df22002a63df4,0xac3df7b4134df424,0xa22df622df05d3df,0x2803df00ec0df0e0,0x314df207b07b020,0x6f1df91f22ec0df0,0x27bbb1df234df7b2,0xdf05208be24df8b,0x27b2334df20202ec,0x12121e95e21edb1e,0xe2003fe232321232,0xe2129b21e95e200,0xe254e200e20ae21,0x81b41b440042925,0x193912e91b41b480,0x1b01b2e01b01b39,0x81099109b90909,0x9198b2e91b91e1b8,0x9009009088088192,0x5922e91b91029102,0xe21e2b1e20e05929,0x1fe2321232121e95,0xc21e95e202120210,0x200e20ae21202123,0xdbaadb29250e254e,0x912e91e1b1e81e1b,0x1b1e8a1ba1b39193,0xe809190912e9a1ba,0x9198b2e91b91e1b1,0x19291922e93e8190,0x1e00e959295922e9,0x10101e71e21e01e7,0x1e205fe0303010e0,0x1010e01003c01e9,0x52e08b0201e200fe,0x1e21e01e72e09050,0x303010e010101e7,0x1030301e91e207fe,0xe20010e019e010e0,0xe1eb1109052e0201,0xb4b1e81e1911904f,0x1e92b2e92b94bfbf,0x3b8e1de93e802fe1,0xb1e81e1911904fe1,0xfe15e92b95bfbfb5,0x54e929922e93e802,0x72b77a7a776e1599,0x9917db7db787872b,0x87872b7ab9a0e917,0x9979979b97fb7fb7,0xbfb2bfb1e8907907,0x93e81e9ab2e9ab92,0xe929922e909903e,0x1e01e71e01707911,0x173df073e01e71e2,0xdf01e91e29e09be0,0x2e0201e204fe0d14,0x73b77a7a772e0109,0x99175b75b787873b,0x8787ab7ab9a0e917,0x7979979b97fb75b7,0x95bfbfb5b1e80790,0x9922e93e81b6e9ab,0x170791199cc7e92,0xe01e71e21e01e71e,0x29e09be0273df073,0x200fe01b2e01e91e,0xadb2e0109022e01e,0xe91e1b1e81e1b3ba,0xba1b1e8a1ba1b3b6,0x1e1b1e809903e9a1,0x922e93e89a4e91b9,0x90998b0e91b7e929,0x22002ab7ab770079,0xaba77aa7aba727cc,0xa02022e0aa01ea77,0x200aa00aa00a00,0xacb1df1ea2cccc22,0xdfad7b25a39fa51e,0x20027b07b20f24,0x22a22a2200220022,0x3eb0c0b0e05a225a,0xc0c30b110c0c30c,0xbebeb0beb0c0ceb,0xaceb1deb6beb666b,0xf2d2df0b1eebaceb,0xf630b36e34df0b30,0xd0b0d6bfb0b453d,0xac90b90c3b0bfb6b,0xf0b0eeb244dfeb3b,0x1d1d6b6b666b2d2d,0x34df0bac0c0cac6b,0xdfeb0b152df60b6f,0xeb0beb101df0b101,0xdf6b6144df6beb0b,0x6b1d6b66b66b69e1,0xc0c30c32b0c0b1d,0xc0c30b2b2df1b2df,0xc110c0b2b0c0c2b0,0xb1d2b6b2b666b0b0,0xd2df0b0e12b2b112,0xf630b36a0f0b30f3,0x6b0d0b0d6bfb0ba0,0x3b2b90b90c3b0bfb,0x3d2df0b0e1644df1,0x2b6b1d1d6b6b666b,0xb1444df0b2b0c0c,0xb111df10b252df1,0xdf6b10b10b1111df,0xb62b6ae1df6b6544,0xb0dfe32b6b1d2b66,0xe2df6b16b16ba0f6,0x6b0d6bfb6b3a0f3a,0x3b98983b3bfb6b0d,0xe36b380dfd1f6b3b,0x6ba0fa0f6b6ba0f3,0xb1e6b1e33b883b6b,0x2b3b883b7e33b883,0xb888e2b30e2b32b1,0x2b0e92b2b92b93e2,0x2b2b3b2b12b12b3b,0xb0d0e2ba0f2b3838,0xb2b10e93b2bfb0e2,0x3df88944df3e2b3,0xbf11dff11dffbfb9,0x2b882b2b1e92bfbf,0x44dffb2b2b92b93e,0x992b899880af4d8a,0x82e2b32b12b37e2b,0x3e2b0e92b993e2b8,0xdfabfbfbab88d1f,0xb2b2b1e92bfbfb8f,0xa0f2b3b2b12b12b3,0xd0e2bfb0e2b3838,0x2b3b2b99193b0e2b,0xdffb2b2b994e2b88,0x2b899881cf4d8d44,0xe367fa0f9e32b99,0xfa0f0b33116e311,0xbb42dfa0f054dfa,0x22df11444df0ba0f,0x3b6b1d1d6b1e30bb,0x6bfb0b0e10e33b88,0x983b0bfb6b0d0b0d,0xb110e3113b3b90b,0x10b13b0b4d10b14d,0xb6e3f44dfa0f333b,0xe12b2e11e2b3b883,0xe1644df2e15e2b32,0xbabc2fabd1f130f3,0x2b9e11e2b4bbbab4,0x1fb0e130e1a0f2e1,0xb1190e13b0e10d0e,0x5e2b4b0ebb154df4,0xdf544df8e386f9e3,0xffb5d2dfc22df154,0xba03df2e3fb86f86,0x3fb86f86ffb3b883,0xf33b883b1e3f44df,0xe33b3b886f83b376,0x6361863b3b61e3b1,0x981e3b88663b8388,0x886862b862b2b689,0x98fb4d4dfb86682b,0x662b61686163b689,0xe98899862b62b668,0xe938862b8862b80,0x1e9886886fb88361,0x42df0b30b0b89986,0x2df3b2df0bd42dfc,0xb60bbe2df0b0b4b,0xc0bd74df0b6b0b6b,0xb5b292df0bcd0ba,0xb0bfc60b0b61f60e,0xec0b754df0b6b0b6,0x1e0b6df62df354df,0xe42dffcfc660b6b6,0xb6b2df5b2dffcfc,0xf0bfcfc6ce2dffc,0xbe0f6b0d0b0d6be,0xdf3becdb0bdbfc3b,0xdf6d1c1c554df454,0xb666b0bcd6d0b072,0xb9f6dec6b1d1d6b6,0x6b666b0bcd1c0bec,0x1cec1cec6b1d1d6b,0xb6b0b6b0b60b60b,0x6fc6b6fc6bec0bcd,0xe11d6b1d6b66b66b,0x33454df30f8d2df6,0xbe0f0d0de0f753df,0x1d54df1e13bdbdb3,0xccf0b8d2df1484df,0xac6b1d1d6b6b666b,0x4df1e1eb0cac0c0c,0xdf9d2df8d2df11e5,0x3df1c1ca54dfad2,0xc0cac06fbbbb06fb,0x52dfb54df0c0cac0,0xc54df2e0df2e0df3,0x2df9d2df4e1de1df,0xc554df354df30fad,0xf853df553df31c31,0x6f0dbb0dbbe0f06,0xcdb0cdb0c3bace0f,0xdf0e1264df1e13ba,0xc1c954dfad2df9d2,0x6fbbbb06f913df1,0x1ceb11ebac0c0cac,0xacebbbebbbeb1ceb,0xff54df0cebaceb0c,0x1bb452df11c1064d,0x1ac12e0dfbb2e0df,0xfbbbb164df06f1ac,0xac1c0c1cac1cee1d,0x336bfc6b0bbb0cbb,0xb2e4cd6b16b1330b,0x1e6bfc6b6b0e36b6,0xf1eb6b663b6b5c3b,0xb41684df140b082d,0xbe74df4e6bbe2df0,0x6b4172dfa54dfac6,0xb5e16e6b6661f46b,0xb6b0b6330b30f0b0,0xb0beb3b0bdb0b6b0,0xb110b11eb1eb1e1e,0xbeb0beb0b60b60e0,0x60b0b11ebeb0beb0,0xbebeb660beb0beb,0x16b1330b336bfc6b,0xb6b0e31e6b5b1c6b,0xb3bdbdb3b1e6bfc6,0xebeb6d1c1c11c1c6,0x6bebeb0b110b666b,0x6beb66eb1c6b1c2e,0xeb5b0b0e1b6b1c5e,0x2e215b10c30b330c,0xd0b0d6b1e230b36,0xacdb0bdb0c3b0b22,0x1b220c2eb20c0c3b,0xb1b0b20c2ac7e20e,0xbac21deb226620b1,0xc1b0e20b622ebace,0xc21b0b1b0b24c0b4,0x1d21d2626224c224,0x30b330bfc0b0b2e1,0xb0e31e0bfc0b0b3,0xb5c0b6b0b6b0bfc6,0x574df0b1f54df3b0,0xdf0bc42dfd84df0b,0xdf1d22df16d0bd42,0x2df0c0beb0b0bf22,0xf1c0b0b8e0df0b40,0xb6b0b110e0bff1d,0xb61ac0bf74df0b6b,0xf0b6b0b6b0bfc610,0xf64df6b6ec0b374d,0x32dff22dfd22df66,0x8a2dfc92df892df1,0xfc0b30b3361f0b0b,0xc0bfc630b361f60b,0x4df3b0bfc6b0b6bf,0x4dfb54df3bec0b27,0xc0b372df6d1c1c06,0x6bfc0b0efc584dff,0x6dec6b1d1d6b6b66,0xb0efc1c0bece91df,0xc6b1d1d6b6b666b0,0x6b0bfcfc61cec1ce,0xec0bfc0b6bfc0bfc,0xfc6b6074dffcfc6b,0xd6b1d6b66b66bfc6,0x43df1e33df172e11,0xb4bbbbb4b6d446d2,0xe2df174e12bacac2,0x1d1d4b6b666b10b2,0xb711eb2bacac2b4b,0xb1bb1416d11eb11e,0x16b1616b1ac1ab1b,0xbb674df1ac1ac11d,0x2dfacf032dfe22df,0xf62c9a2dff92df99,0xf6be0f65e2dfdd2d,0xf6fc6e0f6b80f680,0xdffc653df6363361,0x5c65c874df3b6953,0x1c164dfc54df3bec,0x74df472df272df1c,0xe22dfe84df784df6,0x80f6bdd2df6032df,0x3df6b661f66b6b1e,0xecf91df974dfecc0,0x80f1c6b6002df1c6,0xec1cec6b666b6b0e,0xf66b80f680f6b61c,0x61f66074dffcf64d,0x1f6bec6a74df6fc6,0xec6b80f80f6b61f2,0xcf0b4e166b66b80f,0xfc630b36fc0b30fc,0xf6b0d0b0d6be0f0b,0xacdb0bdb0c3b0be0,0x884df1e1eb0c0c3b,0x6b6b666bccf0b0e1,0xbac0c0cac6b1d1d,0x1deb6beb666b0b11,0xb1fc0bebacebaceb,0x121f0b21f10bfc10,0x1f6b661f6b10b10b,0x1d6b1d6b66b66b66,0xffd2df8c0c8cacac,0x3df5c5c754df6e2d,0xff80dff80df82fb5,0xacdbdb0b0cac0b82,0xcac984df0c0c3b0e,0xc0c0a1df0cfd2dfa,0x4dfeb1eb0e0cac10,0x11df011df652df27,0xdf874df10b10e0b0,0xd6b1d6b66b66b0f1,0x446d2e7acac0b0b1,0xdbdb3b6d2d2d6d6d,0x7acac70c0c0eac3b,0xf0c0eac1a1dfac0c,0xceb1ebc64dfd64d,0x10b10b2d2d6d6d0c,0x66b66b1f1df974df,0x11a1df0c1d6b1d6b,0xcd3b3bcd10e2df2e,0x3bdbdb3b4bbbbb4b,0xe2df2e142f1d53df,0x1eb1eb413df110c0,0x1ac1bb11374dfeb1,0x6b6116bbba74df1e,0xdff33df4e10b1d11,0x46d443df343df043,0xfabab6dbbbb6d6d4,0xe54dfababfaf984d,0x74742e2dfccf7117,0x11eb7ab7ab7bb72d,0xebbbebbbeb446deb,0xfc141fc4ebacebab,0xb1ab121fbb21f1bb,0xf1dfbb4784df6d1a,0xab6dbbab46d4ab42,0x330ceb5b0b0e20e1,0x13df5ba13df0c30b,0xb0d6b1e230b3622b,0xb0bdb0c3b0b220d0,0xc0c220e1213bacd,0xb20c2ac5e20c2eb2,0x210b1220c10b10c0,0x210b10b14c0b4c12,0xbacebac21deb2116,0x1d2626224c224c2e,0x3df112e2df1e11d2,0xb60b60b543df114,0xe12b0bac0b4b0b6b,0x2b2eeb66eb1e1eb2,0x4df4b09fe12bebeb,0x2b66b62b6bb6b6e8,0xae71e174e12b4b1d,0x711be71e170e17db,0xbb12c14141e7dc7e,0x2cdc2c7e41dc1dc1,0x6b14fc6b3315e3dc,0xe0f6b3fc3ce2df41,0x43b3be0f40d6b0d4,0x4cd46b3e33b40e3b,0xb6b4fc46b6bfc3e3,0x3b1e6b02fe343b43,0xc0c4e11e3b7e31e,0x94df30f3e2df1e1,0x13df35c35c194df,0xb0dbbe0f82f113df,0xedb3bace0f82f0db,0xc0e1eb0c0c3bac1,0xc5c294df3e2df1e1,0x82fbbbb82fd03df5,0x5ceb11ebac1edbac,0xdbebbbebbbeb5ceb,0xb15c1494dfebdbeb,0xdf82f1db1ac1bb1b,0x5c5c3f1dfbbbb594,0xe1bbdbdbac5cdbdb,0xbbbbb4b5c3b3b5c6,0xf1513df3bdbdb3b4,0x13df3e1dbdb1e142,0x1e1db1eb11eb1eb5,0xbb11bb5c115cbb5c,0xffcfc0b0e10e31db,0xbfc0be42dffcc94d,0xb1e30b132df11fc0,0xfc5e31e3b6b1d1d6,0xb0e1ee3111e367f,0xe0f6b0d0b0d6be0f,0xe3110e3b0b0e3b0b,0xb0bfc10b1fc0b110,0xa94dffc333b10b13,0x1884df4e11e3b6e3,0x7bb74b7474130f3e,0xe1eb2e1eb17ab72b,0xebeb2b2eeb44eb32,0x30e1fc2e1ab9e12b,0x13b0e10d0e1bb0e1,0xbb4d94df4b11db0e,0xb4bbb2b4ac42b4bb,2]) KE Lh Li rfl (by decide+kernel)
def M1:=[Fw,GN,A::Bh::HY,A::Ap::C::H6,A::Ap::F9,A::C::B4::Fb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Qb:LevelN true KA 8 M1:=levelStep_fast (nl:=880) (nx:=Lj) (decHints KN 322 [0xdfacfd94df61f3e3,0xe3e0f1e80fe0f5e2,0x80f5e31e3be03df2,0x3e0f80f80fe0f6e3,0x21f31e3b1e3a94df,0xb1e30e3b80f3b3b3,0x5c6e2dfacac0c3ed,0xc2edb0cdb1e82f1e,0xfedb3bdb1db3bdb0,0x82f1e5c3db1db303,0xc2edb0cdbac82fac,0xedb3e5c10edb1db0,0xf2edb30edb3db5c2,0x4ce10edb0d2edbe0,0x17dc72b7bb72c747,0x75eb572c7343749e,0xc09fe13b7eb73b2b,0xc42b4bbbb4f94df2,0x4df1e12b2cdc2c4d,0x72c74741e132e1c8,0xb2e1eb17dc72b7bb,0x2b7eb72c74741e1e,0xde1dc9e12b7eb72b,0x4bbbb41a4df2c1db,0xe12b2cdc2c4dc42b,0x72c7474711a84df0,0x74711cb7db7dc7bb,0x7cb7dccb7cb72c74,0x1bb12c1410a4dfcb,0xbb42a4df2c1cb13b,0xdb2c4db4dc44f1df,0x21211e22e121dc2c,0x1e132e15b02fe19e,0xe1212bebeb2b1e2,0xe13b0e120e120e13,0xbe211db0]) KE Lh Li rfl (by decide+kernel)
def MC:L LN:=((MX++MY)++(MZ++(M0++M1)))
theorem Pa:LevelN true KA 8 MC:=(LevelN_append (LevelN_append P7 P8) (LevelN_append P9 (LevelN_append Qa Qb)))
def Pe:=toC16 MC
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Pc:1030=MC.length:=by decide+kernel
def M2:=[BP::Q::E2,BP::E2,AI::W::E2,AI::Gu,AI::E2,AI::HZ,Cy::HZ,AT::Iz,AT::Gu,AT::HI,AT::E4,AT::FI,AT::Gp,AT::Fx,Ac::Q::E2,Ac::W::E2,Ac::E4,Ac::E2,0xcc00cc00::Q::E2,Q::Iz,Q::HB,Q::Kl,Q::Gu,Q::HI,Q::E4,Q::FI,Q::Gp,Q::Gg,Q::Kp,Q::G9,Q::Fx,[Q,E,A,C,EO,D,G,F],Q::G6,Q::E::Gq,Cz::W::E2,W::Iz,W::HB,W::Kl,W::Gu,W::HI,W::Gz,W::E4,W::FI,W::G7,W::E::Ja,W::Gp,W::G9,W::Fx,[W,E,A,C,Dx,D,G,F],W::G6,[W,E,A,C,D,G,Aw],W::Gd,Bk::G9,Bk::E2,BR::HB,BR::Gu,BR::E4,BR::G9,O::AA::FQ,O::N::FQ,O::Ad::FQ,O::M::FQ,O::Ax::FQ,O::Au::FQ,O::Ag::FQ,O::AE::FQ,Ki,O::E::Jl,[O,E,A,C,Av,D,F],[O,E,A,C,Aa,D,F],[O,E,A,C,D,F,Z],O::E::GU,[O,E,A,C,D,F,Aw],AA::Gu,AA::HI,AA::Au::EX,AA::E4,AA::FI,AA::Gp,AA::Fx,AA::Ft,BC::EX,N::Am::F0,N::Gu,Kr,N::I7,N::HI,N::H7,N::Ba::E2,N::E4,N::Fm,N::FI,N::Kz,N::Gp,In,Jb,N::Fx,HB,N::E::FU,N::IC,N::HZ,N::E::A::Fb,G2,Cf::E2,Am::Gu,Am::H7,Am::E4,Kk,Am::Kz,Am::IC,Am::HZ,AO::E2,AO::HZ,Ch::Gu,Ci::Gu,Ad::Gu,Ad::I7,Ad::HI,Ad::Ax::EX,Ad::E4,Ad::Fm,Ad::FI,Ad::Gp,Ad::Fx,Ad::A::HY,P::E4,Ir,P::EX,CE::Gu,M::HI,M::H7,M::IY,M::Ba::E2,M::Ku,M::Ag::F6,M::BY::E2,M::Kv,M::Ar::E2,M::E::BH::EX,M::E4,Km,M::FI,M::E::A::Do::EY,M::GO,M::Kz,M::Gp,M::E::F4,M::G9,M::Fx,Gu,M::IB,M::IC,M::HZ,M::Kw,M::HT,M::E::Ho,AP::E2,AS::E2,AS::F6,S::H7,S::IY,S::Ku,S::Kv,S::E4,S::Kz,S::E::F4,S::G9,HC,S::IC,S::HZ,S::Kw,Bu::E2,Bu::Kw,Kj,A0::E4,Ax::E4,Ax::FI,Ax::Gp,Ax::G9,Ax::Fx,BF::E2,A9::E2,Au::E4,Au::FI,Au::Gp,Au::Fx,BX::E2,Ba::E4,Ba::G9,Hh,At::FY,Be::E2,Bl::E4,Ag::E4,Ag::Fm,Ag::FI,Ag::Gp,Ag::Fx,Ag::Ft,B9::E2,BZ::E2,AE::E4,AE::FI,AE::Gp,AE::Fx,AE::A::HY,Cm::E2,Ar::E4,Gz,IW,AJ::FY,E::Bo::EX,GS,E::H::Hp,E::Fy,E::H::Ft,Kq,FN,E::H::F4,E::H::Fz,Fq,E4,E::H::Fl,Gj,IA,E::H::Gv,I9,Ko,GT,FH,E::Bg::EX,HG,I5,E::Y::Ft,E::Y::F4,E::Y::Fz,E::Y::Fl,E::Y::FY,E::Y::Gv,E::Kb,G7,I8,E::Aq::Gv,E::Ja,E::Jm,E::A::BK::EY,E::HW,E::Jn,E::A::Cp::EY,Ks,E::GV,E::A::Kx,E::A::BM::EY,E::A::Ap::Hn,E::A::Ap::Ho,E::Hi]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Qc:LevelN true KA 9 M2:=levelStep_fast (nl:=1030) (nx:=Pe) (decHints KN 26639 [0x9db0e93b0e93c0e9,0x80e980e9a993c3c9,0xd9f0e9fb0e9fb0e9,0x1e92b9910e9eb919,0x80e9d6f731df9911,0xe91b95950e980e9,0xb2b1e81e2bdbaa2b,0x2ba35fdb2e9db2bd,0x90f2e9afbafb1e8a,0x81e92bfb2bfb1e89,0xe133e13c7e15e93e,0x90f1150e150e18b0,0x2b1e51b881b06fe1,0x981e5e6f59e12b99,0x3b99193c0e91e589,0x3c992b99dc11e9cb,0xdf51e980e980e93c,0xf0e914ffb9959690,0x1e918fdb9979df1d,0xf8f9908f01e9baf7,0x2929090929a9974f,0xdbaa2b0e920e9cc9,0xdb2b86680b2b2b0b,0xb2ba0bdb2e9db2b,0x60b1e9afbafb8668,0xed2e92b0b2b0b60b,0x9b0e05e96886889,0x3df11e0a63df7001,0x53df00463df0e013,0x1e0f1f59e0353df2,0x70e070e0a0091f2,0x21e007f29e0e4f2e,0xeda00f6f91e0f4f,0x1e71e21e01e71e07,0xba0b1e2de095f3e0,0x251df7101e27e0a0,0xf03d1441df730cb3,0x8b03c54f44fb3f08,0xd509f28b08b03030,0xdf6f98b8b36f250d,0x22002db7db77007e,0x26f0e4fa79727db,0xc22002090a02022e,0x7f2045f2a99a2ccc,0xcb71e0a29202020e,0x3c00b3f0e0dc71e0,0x33f21e00a0df29e0,0x71e010e0e05df900,0xdf0701e71e21e01e,0x9be0aaf072e0341,0x54f044f01e91e28e,0xe0041df0f31df0e0,0xe09022e0201e200f,0x9b0e0dc71e0cb72,0x9e4df0e0ae4df0e,0x15df90020e023e,0x71e21e01e71e030e,0x28f072e017f0701e,0xaf01e91e28e09be0,0x5f2e08bae01b2e0d,0xb5809022e0201e2f,0x89b9b455bc0f83b5,0xf83b440f83b440f,0xb81e3b583b53b3b4,0x5b43340e38b81e38,0x2c5b9c5b9c5b2d44,0x40f43b349b885b3b,0xf9b1e39b42e34343,0xb4889b433449c438,0x138389b889b5b335,0x103e13b03e13b73e,0x142f2e142f2e170e,0x120e150e120e100e,0x473730e7179e1ab1,0x5b1e7be0df11f1e7,0x170e19b0e790e72c,0x9e19e72e171a05fe,0xe71017a4baba7e4,0x703e78b07717173b,0x73b3b1e73b1b3e70,0x20e75b7272703032,0xe70e3171e3170e3,0x75b0e7477eaf7171,0x7379b0e790e75b0e,0x37737372e373730e,0xe75b7370e33e7a1e,0xb44a88a1e5b43345,0x35b843843443a5f5,0xc3e13b0c6e1a88a,0xc2e10c0e10c0e13b,0xc0e16c0e10c2e10,0x1e13c110c0e150e1,0x3c05fe10c6e13b0c,0xdf34345b29f171e1,0x2d11f2d5b4b5bc51,0x3c93c9b2b5b4b11f,0x74b747473e19b2b9,0x5e139f17ab72b72d,0xf2d4f51df4b2e12d,0xb4b2d2b43c42b438,0x173b04412174472,0x47470707478b2441,0x273b3b0e473b1b0e,0xb4278b248035d043,0x73b433170e324475,0xe373734743733141,0x40e39b1e34737372,0xe45b40e74414145b,0x70e498985b0e45b0,0x47475b4770e37374,0x889b1e5b43347874,0x885b38383443449b,0x5b3e13b0e123e15b,0x2e13b2e18b23e13b,0xe18b21e15d31e13b,0x4e13b1131120e150,0x45b5b9b06fe13b5b,0x41e139f17427f5b7,0x314889b45b45b433,0x19b5b98987e5b1e1,0xf0e5b5e15b0e131e,0x5b38385b35b5b3fa,0x83b42c89b9b45b88,0xb2c81e3b2c83b42c,0xb5b2c83b5b8b81e3,0xb3b8335d33b38b88,0x3432c43b340e38b8,0x39b42e32c43b3434,0x45b44b4f51df9b1e,0x889ba5f433b3442c,0x33faf5b5b2c2c5b4,0x3b2c5b9b889b5b3b,0xe938383b9b82c85b,0xdcdb1e9cb3b1e910,0x980e9a9990f90f99,0xe9fb0e9fb0e980e,0xc99db0e9db0e9ebf,0x1e9a81df581df993,0xe980e980e937f9bf,0xbaadb0e9fb0e9fb0,0xcdb2e91edb1e82ed,0x9afbafb1e8a0bfa3,0x81e91efb1e893c2e,0x9cb3b9919ed8e93e,0x9eded992b99dc11e,0xfb95950e980e980e,0x68fdb1e9ef1df0e9,0xf181df991bfdb1e9,0xc9979f7bf1e9b81d,0xe9fb0e980e980e93,0xbdb2bdb2b0e9fb0,0x2bdb2b86680b2b2b,0x80b2b2b0bdb2e9db,0x60b60b1e91efb866,0x8893c2e92b0b2b0b,0x81df0c10b5e96886,0xbf8c0c0b315df0cc,0xf9b3c3c0b324df12,0xdf544df571df471d,0xf364df771df0b644,0x66c0b6c64c0b464d,0x4c6b50b56b4c0b4c,0xfdb0c8c0b3c58f3c,0xa61df8c8c091dfa9,0xc0c8c8cdb0bb61df,0x66b0b8c0c0b0c8c8,0xf3c3c6b1d1d6b6b6,0x661df561df0e3c4b,0x59f0be3f46f0b84f,0xf6bfb0bb5f680b86,0xc3c0bfb6b6af0b6a,0xf48f1e3c89f958f3,0xb661df561df69f5b,0x1d1d6b6b666b46f0,0xb6671df0b1e3c6b,0xf0b6af6b0b861df6,0xbf6b3c0b3c0b6b6a,0x66b66b6361df6b63,0x399fdb191d6b1d6b,0xbf3d1271dfdb39cb,0x9ed37f9bf90f79f7,0x95fb8b98b839388b,0xcdb8c3c89f98bfb5,0xb885cdb8cdb8cdb8,0x9abf9dbdb8cdbfbd,0x3f84f681df3c3cdb,0xaf6affb56f886bfe,0x9f888bf3c993cfb6,0xc993cfb6af6affb4,0x88461df4d847ffb3,0x99230e9fb99fb899,0x9929b9b92db9923b,0x27b2928927b9927b,0x93b0e9c5f0e97b29,0xe91b0e99b995b0e,0x28b29299b4f8997b,0xb3b22db2e2997b92,0xdb3b228823bdb3bd,0x280e27b27bdb2e92,0x2288291e2991e2a2,0x922822821e92fbfb,0xf8c0f7b58929292,0xf7b3833b40f857bc,0x857b461df80e9b40,0x838388b8742df7b5,0x3b12ff5f891df88b,0x12f4d7b7b12f4d3b,0xbb4fc3f4d4d12f4d,0x2f3b7b3b32f9b889,0x9b3b883b3b32f3b3,0x91df5af9b8791df8,0x7b887b7b591df7b6,0xb5af9b891df89b9b,0x89b889b00f8800f9,0xbfcb90faa1192b1e,0xba12b11aa3c84f90,0xf0bf2b2ba1aebabe,0xc82dfaa12b11aa84,0x9d7b9da1b7bd82df,0xa1ba5ad5a1bad1ba,0x3b2bdc2b90f3a1df,0xcbfb91dfdc2b3b2b,0x82b87b00f2b0ea3c,0x2fadfb2b00ff91df,0xf2baafb15f12f2b1,0xa90fa92bd9f91a1d,0x2b7b2e2babaa2bcb,0x1df2baac2bac2bac,0xcbfb91df90fa2b2a,0xdaada7ba7bbbf1ea,0xb90fa3a1dfa2baaa,0xf2b7b2be91dfb9f2,0xa2b0ead2b15f991d,0xb0a1df5c0dfa2b2b,0xa7b7ba7b591dfad7,0xfa7b1192aadada,0x2291df00f988c2df,0xe9b12b3833b1811a,0xb2df7b1812b49f80,0x25857b1e2383822e,0x2dc2b3b23b3bdc3e,0xe87b1df2a2a200f,0xf212f2fb200f00f2,0x2ba9b9298a2fb212,0x28823b2b3b2b3b22,0xb87a1df89b22b3b2,0x6a1df5a1df5e0df9,0x29b9b6e2991df2b2,0x28b4f0e800f29b1e,0x9b889b22540df2b2,0x828282200f2200f2,0xab0ea17b3f0ea9b2,0x22aa1a1ae3f1ea17,0xa1e0225a5a1e21e0,0xa03c1ea0dc7a03b7,0xdf12fa2a07b08080,0x9aa0c3ffba2a0590,0xb7ab77a00ab7aa90,0xa7aba727cc22002a,0x2021e0bbf0ea01e,0x2cccc22002a1e0aa,0x2020207b207b21ea,0xa77383a779b1ea2a,0x2a2aa1b8aa56f80e,0xc8aa1e25d0a0e08b,0xdc7a03b7a1e022c,0x1dfaa0db1dfaa088,0xb2a012f2a07ba08b,0x3b77007aa9098a0f,0xab87273b220023b7,0xd28a080a00a00ea7,0x22002a1e00ea0204,0xdfad7b2a88a2cccc,0xa2a027b07b20aa1,0x1a0cab0ca1aba282,0x35fcb3caa3c3c93c,0xaa1e3ca9b3caa119,0x64dfaa135fa74df1,0xc7b6ca4c7b464df3,0x4ca5ad5a4cad4ca6,0x3b0cdcab3c5b1dfa,0x9a1dfdcabcb5c1df,0xab8caa8cab3b0cdc,0xc7b7bab0cab0cab,0x3b1dfaba0cab0cab,0x90fcbfb91df3caab,0x7b87b00ffa1df0ea,0xadfba7f00fba1df8,0xcaafba7f12fad12f,0x3ca93cebf94b1df3,0xfb91df6b1dfaacba,0xaadaada7ba7baacb,0xdf3c3ca5b1dfa3ca,0xa1df7b7b1b1df0b1,0xa7f1eada7f6a1df5,0x7b2b1dfa7fa3c3ca,0xaa7b7ba7b691dfad,0x29244383a48a3c3c,0x8b2a23090cb0a08b,0xa1b81ba6bf89b9ba,0x8b2a2005d0a0227b,0xdc20e022dd87ba22,0x3b440043b27b03b0,0xdf84243b220023b4,0xb000f28807ba89b1,0xb0fb2aa07b000f27,0xc5f900a27b012f27,0x8a007b07bcba0092,0x9ba7b0204d2a080,0x8a2adad220029b1e,0x82020207b207b2a8,0xe9b17b3833b18a2,0xbd4df00fa7b8b292,0xbf88b2a285f00f98,0x822dc4df7b1817b8,0x1f2e25857b1e2383,0xb00f3b3bdc23b22b,0x1f3b2dc00fdc00fc,0xf3b228823bb1f3bb,0x9b8bb1df89b2540d,0x24a1df2a200f23af,0xfb9f21b1df0b1dfa,0x9b1e29b9b6e2e91d,0x2f2fb200f00f20e8,0xf900f8a2fb212f21,0xf8cba00f9b924c1d,0x540df2200f20e8b4,0xf29b889b22540df,0xf200f22ab1df00f0,0xaaab99b282828200,0xa37f9bf9915eaab9,0xa87b9d6f731df99a,0x9aaad9aaad9a87b9,0xdbdbabaadca3b6ea,0xdbfbdb887bdbdbab,0xea88eea9ab9adbab,0x7ba1e8aa0e91ea94,0xfb1ea590df12f1ea,0x7b887baa1e9aac3f,0xb7ba1e9afbadadfb,0x9a99a899887b7b87,0x1df990ea1aeb9aa1,0xed2ea1199a81df58,0x95a1b9a87b9a81b9,0xb2bdb2b2b3ea9aa5,0xb882b3b2eadcadb2,0xea9ab9adb2bdb2bd,0x87b0e91ea94ea88e,0xa1e9a2bad2bfb2b8,0x2f0eafb0ea1e87ba,0x7b87b7baa1e91ea1,0xea17a99a899887b,0x1a1a681df1ea17eb,0xa5a1e21e022ed2ea,0x2b72b770070e0225,0xc220023b7a0a0dc7,0x6b1df1ea7aba727c,0xaa02021e0aa0a0aa,0x2b22002a90faa1e0,0x2a080807b01ea2cc,0x9a900ea012f2a0fb,0xa2020207b207b2a0,0x9b2c7b3833b2c8a2,0x6f8be4df7b47f80e,0xc3f7b8b8dd4df7be,0x3b4f88b88b7bc3f8,0xf88b8beb1df8385d,0x1f3b7b3b51f33fc9,0xfc3f3bfb3b51f3b5,0x89b3b883b3bc3f82,0x2b1df96f9b8fb1df,0xc3f7bfb7b0a1df7b,0x1df7b8b4f87b7b0e,0xb96f9bc9f89b9baa,0xdf00ffbc3fc3ffb9,0xb889b00fb4f88ab1,0x8c3f89bb4fc3f4d9,0xa889a8891e8c3f9b,0x230e8a889a889a88,0xa822b4f899888b29,0xbab3baba22a2e289,0xb3b22882a21e8a23,0x82a22a2aa898982a,0xe2882e2822a2a282,0x4d22882a21e8a281,0xa282a2992899824d,0xdffb828892998282,0x9289299282822eb1,0x3b1dccb9cb3b1982,0xed4dfab9ababf90e,0x9cb919fb9fb98989,0xccbcb3bcb3dcbdc9,0xb883b3bcb3bcb3bd,0xfcbcb3b3bcb3bcb3,0x1dfab2a1dfab3b1d,0xb701dfabfbab889b,0xfcbdccb9cb9cbcbf,0x1dffb7a1df88bb1d,0xbcb99cbfb701df70,0x88791df4d8fb1dff,0xcba79a7cb99cb899,0xb929a22002a9a9cb,0x2cb7cb770078bcbc,0xb0ea1df727cb2200,0xfca1dfda1dfcb70c,0x2022e03a1df05b1d,0x2cccc22002cbcb00,0x20c9f2dbf00cb1df,0x30e920022e0891df,0xe9dc11e9cb3b9919,0x993f1df0e94f1df0,0xfb95950e98999b9b,0x1df3b1e9ff1df0e9,0x20e97c1df5b1e99c,0x94f8999b99e9f929,0x920e9fb9298b21e9,0x1b1b0b3b2b3b2b0e,0xe91b2b3b1b86680b,0xb86680b1b1b0bdb2,0x60b60b1e91bfbfb1,0x8891b2e91b0b1b0b,0xf8c0f4d555e96886,0xdf3fbf3b40f855c0,0xf40fbc1df5c38f42,0x2dfec1df461df8ac,0x9bf32dff9fe7f814,0xb1e58b838388b80e,0xf4d1e54d54d54d53,0xf3b32f9b58594f14,0xb883b3b5532f3b32,0xf5af9b8fc1df89b3,0xd88bdac1df55cc1d,0x9b9b585bd9b889bb,0x1b3f12b11e89b1e5,0xf2b3e10a2df12b0e,0x2b12b2b26f0e2b84,0x51b1b9d0e2b1b1b1,0xbd0e183e13cae15e,0xb0e190e150e150e1,0xdf1b11d1df0bfe19,0xe2b1e51bd01dfd01,0x12b1155e12d1df11,0xb2b1b1e53d1df52e,0xb0e19b19b11e52b1,0x2b49f63e13c2df12,0x6362619b12b2b262,0xe16f1dfbe15e5263,0x150e1bd2e1ee1df0,0x5fe19b0e190e150e,0x51b661b1e15d1df0,0xe15183e19b889b1e,0x68681e5bd52e19b2,0xbed2b0bed090b1e5,0x9b09b0b3ce3f90bc,0x63df30fed1df2b11,0x3df17d1df130f0bb,0x463df02bae3f0bf2,0x43df743df2b2b00b,0xb2600b0620baa0b8,0xb3bab2e122b1e520,0xd0b3c57f0b2e13b0,0xdf5fb0bbd680b86b,0xcf6b55690df5dd1,0x9bd1dfa9b0b14ffb,0x1cb9beda90bdf1df,0x1516b162e1ab11a1,0xbeda1cd1df2b16b,0x667b11d1df0e157f,0x1510b10b2ea556ba,0xad1df6ba1e1a0b15,0xb5a67b6a6ac1df55,0x3dfbd2b6b8b09856,0xb02ba491dfbd986a,0x1a3df34e1df3b788,0x8b83df70e1dfab38,0x93df1e1df080a56f,0x6b28280808280ea2,0xb1a1b1b821bcc8cc,0xbbda0e81ab3ba3b3,0xdbd1bfe1df1b1a11,0x9bafb1b5a51bfbab,0xb6b3baaab9ba9898,0xb3b1b1b881b3b1b1,0xb4afa83e1df8a1ba,0x894f0e8bd1ba1ba6,0x1ba88a1baada1b1b,0xba1ba1b8aa2e1b88,0x8bd1b82e1dfbdbd1,0xba88a8bd894f88bd,0xf14df2b1bf90ecb2,0xbcb2be14df2bbaf9,0xdf9fd0df87c1df9c,0x8f2b2c9224df8fd0,0xb1db1e12c2bc8f9c,0x91db1db1db182e1d,0xdf115e1dfdc2b1dc,0xb0e1df886e1df7d1,0xf2b992bfbc8fc8ff,0xcb2b1c8f1fb18178,0x1df4d888ffbcb1e1,0xb112b992b89988bc,0xc0b415df0c002df2,0x90bc14df15e1df10,0xf90bcb3c2b0b3c3c,0x3c0b9b3c9b0bede4,0xb284df744df2b2b,0x44df544df2b2be4f,0xb6c64c0b3c3c0b6,0x4c2b1e54c0b4c66c,0x11cb502df3bac2e1,0x1ac113b0bdc6d1df,0x6b16118c118c1ac1,0x3c2b10af2b16b151,0x86bd0bed57f0b0e1,0xb6b1e5fb0bbd680b,0xef1df91cf3c9b0bf,0xe1df1cb9b3c2b90b,0xb6b666b57f0b0e1d,0xf0b2b3c3c2b6b556,0xf155d1df10b19e1d,0x13c0b1ee0df5ee0d,0x1df55ae1df6b3c1e,0x856b52b66b62b6cc,0x38515df3102df3b4,0x298d14df46e1df5c,0xf098aa4df02b7b8b,0x7b6bf88b22b1bca,0xe9b1a4df0f1df08,0xd8dd6b2828080828,0x7b3b3b10e1b821bd,0x3b7b3b4b0df3b1b1,0x1b1b881b3b1b1b6b,0xb81f1df89b1bbd3b,0x11bbd1b0e83c0df9,0xbdbd1bfd1df1b11b,0x9bfb1b51b51bfb1b,0x1b1b6b9b9b98989b,0xb1bbd1b0e894f87b,0xb9b889b1b1bbd7b1,0x9b1b89b9b2e1b881,0x2e8bd1b8bd1b9b1b,0x615df1e2b99b889b,0x3f0e2be14df1e2b9,0xf992b2b79f7bf99b,0x2b8e9f90e2b74ff8,0x92b2b34f92b871f9,0xb10e2b92b2bd90df,0x886e2b3b2b12b3b2,0xb0e92b2b92b93e2b,0x1e81e2b12b12b9b2,0xfb2b52b50e2bbd2b,0x3e2b9b2b10e99b2b,0xfbfb1e1df880f1df,0x2bfbfbd90dfd90df,0x2b94e2b882b2b1e9,0x8f9f4d82f1dffb1e,0xe2b792b992b8998,0xf14df70e2b9715df,0xf099b81df181df99,0x8290ea90f2e2b08,0x22bcc92b2b292809,0xa3ba12b2baa0e2b9,0xa2e2b882e2b3b2b1,0xba2b2b0e92ba92b9,0xadafbfba887b2ba2,0x2b1a2b2ba1e9afba,0x2b2ba1e8bd2b9ba1,0x9199ba2ba52b5afb,0xb9aa2e2b882b9ba9,0xf4d85f1dffba2ba2,0xb11a99a89988ec1d,0x130b815df3202df3,0x2b8bf0b024df178f,0xb290bca4df2b20b2,0xb3390bcb5d2b0b8,0xb620b9b9b0b8b29b,0x20b8b22b630b5d32,0x113b13b1e121b1e5,0xbdcbd11cbbd3b3b,0x811b1511b162e13b,0xdbd0b3af9b18f1df,0xd0b4d1dfbd9f1dfb,0xb2d1df119e1df0bb,0x89b1b551b1b661b0,0xe5fb0b0e1880b9b8,0x1df9bd89b0bfb1b1,0x811cb9bbd9b90bff,0xb0b4d1514d51180b,0xf1dfbdbd1b9b1e19,0x859b6868bd6bd557,0xb3e1915df12b0e15,0xa12b2b0a0a681df2,0x2b02b21b90f12b11,0xe1df10fe15e521b0,0x1e5a7ba1b1ed3e1d,0x80e1bd3e1a9e11ea,0xe19b0e150e150e1,0xb2ba1e5af1df5119,0x3302df3b2c81e5a1,0xdf2c88f5c38a15df,0xb4df5f1df47f8124,0xbda4df2f1df45f85,0xb14f814ffb8b80e9,0xdf88b838388b88bf,0x3b51f3b51f97fcf1,0x4f3bfb3b51f3b51f,0xb3b883b3b14f82f1,0x1df96f9b8bf1df89,0xd1df3d1dfaf1dfae,0x4f8bdfb14f14ffba,0xb9b889b2e1dfbd89,0x7f1dfbdfb14f14ff,0xf1df89b9bbd94f88,0x94f14f4d9b96f9bc,0x91e814f9b814f89b,0x5b0e89b15df3b0e8,0x862b8292889224df,0x899868b29938869b,0xb88928892b82994f,0x61861b1b63b2b3b2,0x2b3b1b86683b8168,0x861b1b62b898981b,0xd1b86682b886862b,0x86169b689981b4d4,0x61b61b668662b616,0x8562b80e981b8898,0x6fb0e8610e90e865,0xb11899861e988688,0xb92babf91dc19cb3,0xb989890e3bea4df2,0x13dcbdc991e12b92,0x3b182e13bdc1cb3b,0x10afcbcb3b3b13b1,0x1df881f1dfcd1df1,0x2b992bfbbbbbfb3e,0x2b1bb1fb1818f1df,0xbf1dffbcb11911cb,0x92b89988fc1dfbb8,0x2b90e1402df112b9,0xb11e589891cb12b9,0x51b881b08fe18b1c,0xe11e5cf1df5ce11e,0xf2b68f93dcbdc2b5,0xb615df2b18f9715d,0xdf839389c1df90e3,0x76f976f2b86f9b15,0xbcbcb402df986f2b,0x83b3b2b3b2b3bcb3,0xcb93b3bcb3bcb3b8,0xdf2b2b002dfcb3b9,0xb4e1df88102dfed1,0xf3b993bfb76f76ff,0xb76f2bfb2b88202d,0xbcb3b402df93b3b2,0x88fbf4d8302dffb3,0xe0aa5e13b993b899,0x21e0229b1a6e1aa1,0x1a3e1a10fe15e52,0xfe100a00a05051e,0x150e150e180e17b0,0x20205507b55e1a0e,0xacb911393a111e50,0xa1e1cb99baed9b3f,0x58b98b839388b99b,0x82e1db1a1e18ba1e,0x1d02df91db151db1,0xba887ba113cfb3fa,0xdfb3fa94cf9aa55f,0x11911a1515181b02,0x88902df55c02dffb,0xb9b1b1122595a899,0x2119b1b8b1b229b1,0xf21b211b1b2eb1b1,0x1b2382df21b2482d,0xb21b1b21b1b1211b,0x5b1b9d0e1b252521,0x3c1b1b5b1b31b31b,0x1b231b9b31b1b2e2,0xb9b1b221e1b228b2,0xbac222b9b1b91b91,0x1b1b222b0e1b21e1,0x221b1e21b1b1e2b2,0xe27b22b1e21b229d,0xe1b21e1b0e21b1b0,0x2b2e1b221b221b21,0xe28b0201b221b22,0xb2129b0208b0e29b,0x1212e21e02210e27,0x221e0225253e27b2,0x30203c1e205b2303,0x8b1e20dd1e202030,0xcd0df29b2209220,0x27b00226b41b4220,0x1b0e2022a47b42e,0x20202020220020,0x2022022a7b1ba2e2,0xc20c7b14e2a1e02,0x4df9b7b8b4c2217b,0xdf9b7b8b4c229bc3,0xc2844df24c29bb34,0xb1211b4c2444df24,0x524c23c3c2264df1,0xc5b6b3c6c7b4c252,0x5cf5b8c3b012df30,0xb0c8c228c8c36bdc,0x6c7b7b8c26b1b1b6,0xb7b3c3c7b28c0c22,0x37b9b36c7b2e20e1,0xdd6bdd6b228b24c2,0x9b7b96b93c9b7b22,0x24c226c1e20e1b22,0xe21b1b0e27b27b1e,0x6b1b7b24c1b4c1b0,0xc7b3c226c226c21b,0x27b223c223c3c7b6,0x2e21e02210e2eb21,0x11208b0e21b2121,0x225253e29b0e2112,0x5b21b41b420020e0,0x42e22b0022322030,0x22020221b22a42b,0x1b20202020220020,0x20a1b1ba2e20022,0x9b2200e200e20303,0xe02202200e209220,0x2c9e53536e53e2a1,0xe5242df0e540f3e5,0xb51e3550e3c32df0,0xb1e5d42df32f1e58,0x340f4112df345af9,0x340f367f3351e355,0x3341e532f34340f4,0x5b2e5335432f43b4,0x534e59d06fe535b3,0x53533e56c5540f53,0xc9b0e5a42df0e58b,0x9cbb1b1e5bb9cbb9,0x2df2e5bb9cbb9c1b,0x9d0df1b9d9d1b521,0x59d0df591df312df,0x2509d1b9d1b5e59d,0xf024332c0f052c0f,0x2c29c29c2ecf20ec,0x40f40f43b2ad22c,0x2df9c5059c40f033,0xb9b08b030308b034,0x40f0e42df32f40f7,0x3040f45af9b40f3b,0xf4912df34612df0e,0x40f432f343003340,0x512df09c01af6cf3,0xc3b200207b03b1e0,0xc0f25002023b32f9,0x8bf1f55c0fc13df,0x21e52005452d5c0f,0x40f07b5ad591ff1f,0xf12df55040f43034,0x8b030308b06c98f,0xb7be7f0b42df7b9b,0x5544512df008cf49,0xdf7b49cf420027cf,0x5212df55098ff12,0xf57b500207b07b1e,0x3c0f0e302025ac1d,0xdbb0d2d440d3e35,0xf2e31e3b316f3bb,0x8e3532df0e350e34,0x3612df3e39b0e33b,0x4bb4622df1e33b6e,0x1e3b1e343b43b1e3,0x40df53e353c0f4e3,0x539af31e5440df54,0xe3442df3e33b53b,0x33b8e340f33032df,0x822df5e357e39b0e,0xb1e31e3b1e37cf55,0x5b541e33b53b53b3,0x5b4334c0f455bc0f,0x5b9c5becf2d4ecf4,0xb5becf5b2c2c5b9c,0xc40f40e340f40f43,0xe38b4b22df9c5459,0xf432f10f9b48b41,0x40f4f22df339b3b4,0xf34340f42e343433,0x49c4e22dfd22df32,0x5b432f43b43348cf,0x35b3b32f9c3b5b33,0xc0f455c0f5b5535b,0x2c5b1e52d5454335,0x40f40e53b5ecf52c,0x722df440f4642df4,0xb9b48b41e38b40e3,0x34349b3b40f432fb,0x32df34343e30e50e,0xb432f43b43344551,0x5b35b532f53b5335,0xf41f5541f541f53,0x1f541f5c0f41f55c,0x6c41f6c54c554c54,0x40fc22df41f541f5,0x152df052df3632df,0x2dfb12df40fa12df,0x2dfd22df3522dfc1,0x2df1af6cf732dfe2,0x6c822df55132df62,0x64f38f832df64f1e,0x6cf1f98ff12df0e5,0xb64f8b6c36c36c8b,0x361dfc42df932df9,0xb32df59b64f461df,0xf1e6c98ff12df0e5,0xc6c64f691dfbcf64,0xcc1df564f6c56c56,0x305320021e31e6c5,0xa6f3bb2bb2c0f330,0x30f22df333b23b23,0x3b2e30033112df7e,0xe0bb0732df340f03,0x330542df303b03b2,0x309b330303030305,0x3031e3b3003303b3,0x35352e3536e52e30,0x350e3912df1e31e5,0xd32df31e51e33bbe,0xf3222df2e3e32df3,0x2e3531e3b1e3322d,0x3b0e39b6e31e53b5,0xe50504e5002e53e3,0xf2e540041e553f2,0xb4bb420023550304,0xf1f0500e5b32df57,0x5001e507b07b1e05,0x509b55030308b02e,0xd1e3020250902df5,0x3bb0dbb0d4d0d4d0,0xf2e3539b889b3b8f,0x4e39b8e332f1e3c0,0xb1e39cfbbbb832df,0x32f39b791df883b9,0xf883b9b1e332f2e3,0xe352e332f39bfc1d,0x4d22002423b233ba,0x29b28233f33f24d2,0x44004c0f250c0f05,0xf49b88420023b43b,0xf030332df432df40,0xcf922dfa22df3440,0xb5af9b2e0312df0b,0x29b9b09b0891df89,0xdf942df9b889b200,0x25412dfe7f050842,0x4f8308b0308b0020,0xc9e597fbe5891dfb,0x1b881b1e53b9c3b9,0x30e53540f59b889b,0x59b889b1b881b1e5,0x3e5422df2e5042df,0xe5358b51e84e59b,0xe12b3df711594f53,0xe120e103e172e105,0xe53dfab1e150e150,0x3e1cb174e1eda1e1,0xc576e5473730e717,0x170e13b0e7ab0e72,0xe171ab5e152e14be,0x5459e11e71e51e72,0xf0e710171e51e41e,0x3e78b07717173b3d,0x35d073270e377070,0x720e75b7278b2770,0x4afa1e7f93dfab1e,0xe3117733cb37317,0x50e74771b71710e7,0x73b0e7ab0e75b757,0x34331b1e37730e73,0xab373773775b3737,0x345e75b7370e33e7,0xdf5b441e1b1e5b43,0xb35b443443443552,0x7fe11f3df0e11e5,0x1cb1152e1cb5e1cb,0xbcb3b1e51b331b5e,0x3553652df59e13bc,0x44df2e11e531b31b,0xe1944df2e1f94df0,0x4c0e16c3e1d34df2,0x4df8c1e150e150e1,0x52df1e13c3c1e177,0xdfbe1b52df6e1cba,0x71e18c5e152e18e0,0x5e55b1b34345b1b1,0x73e13b2b1e8c3b2b,0xdf17ab72b1e57474,0xdf518c2e155e1752,0x71e541b41b1e5852,0x177b4df044121744,0x3470707478b24410,0x75b427240303270e,0xa4df4b0df0e47244,0x33173c0df9b0e478,0x7347437331417cb4,0x5b373434331b1e34,0xe34b0df37347347,0x45b40e74414145b4,0xe45b0e45b0e4545,0x7475b4770e373747,0xe1b1e5b433474744,0x11e5b34343443441,0x13311394df0e123e,0x150e150e120e133e,0xf9b1e18d4dfb1f1e,0xcb5b4e1d52df113a,0xbb1f5e152e15bce1,0xf174452df5b745b5,0x3b1e543341e1752d,0xe5b5e51e1314b1f4,0xe131e13b0e5bb1f0,0x53952df55b55e150,0xc2c41e535b35b535,0xdf42c58b4df42c52,0x2c52c5b8b50e3494,0x4335d32c38b58b5b,0x51f2c2c9b58b8b2c,0x6f9b2c3b2c5205df,0x32c432c4e52df349,0xe32c42c34652df1e,0x1f3432c432c367f0,0x442c45b455852df5,0x1f43b552df4367f3,0x3952df5b51b55b45,0x5b1e551f53b567f3,0x35b35b2c3b5b2c2c,0xcb3d7f25df7173d1,0xcb12c12c14131331,0xcb3bcb1935dfcb3d,0xc7334711b52df0e1,0x2dfcb7cb73b7bb72,0x367f3cb33cb311c5,0x33b3cb3b35cb532c,0x1bb12c131d52dfcb,0xbb3e52df2c1cb13b,0xcb3b33b33b3112df,0x18b2e13d13d13b2c,0xdf3d13d18b18b18b,0xdc5e8bf52df11062,0xdc18b18b18b18b1e,0x7e15d1e1de8b1dc1,0x2df8e156e130e16c,0x205fe15119d3e158,0xd52991df22b1e51e,0xf111e52b29d21e59,0x33df7e18b3dff13d,0xe150e120e103e18,0x9e1a0e1a53df0e15,0x9d09d01b01262df,0xf5462df5502e501b,0xa26f0792dfa2b025,0x2df1262df0bfe12b,0xf00e0df01b01e136,0xa500e50551b00e0d,0x12b0bbfae62df02b,0xe150e150e100e12,0x62df5111d1df0e1a,0x62df1e5020205506,0xab3df023df172df1,0x3df362df262df1e1,0x962df151512101d3,0xf0e0a1f01e1071a1,0x6f0df5a62df50a1,0x17101a0a0562df25,0x21e0a1ab12151210,0xf50762df20a0a050,0xf11525202020212d,0xdf08fe1bb3df123d,0xe0df0e0df1b1362,0x62df2bb62df2e51b,0x62df50afe12b95fd,0x52b1b0e0df1b1e5c,0x31b31b776c0e1b1e,0x1e0220e06c1b1b77,0x3df1baa221e1b1e2,0x1b0eb710aa1b1bd9,0x1ba1f1b009d1b017,0xb01b1b01b1b11001,0x92dfa1b01b250521,0xb71b770072ba1b08,0xba7ab7271b220021,0xd01b01b01b1e01b1,0x20a0a1b0201b21b9,0x1b1ba21e1b0e2002,0x1b20072df1b1b2a,0x1a21b201b29d021b,0xe132e1333e13d73e,0x2f0e133e10c113d2,0xdb0e12c0e10d0e10,0x2df17ae1eb13b0e1,0xeb1b7eb49d71b497,0xc72b2b1b75eb571b,0xfe1eb0e12b7ebeba,0x74b7474172e1eb02,0x1272df17ab72b7bb,0xb4372df4b2e1bb5e,0x4bbb2b4ac42b4bbb,0x333e12f3df43e12b,0x8b21e1334e16c7e1,0xe1db0e120e11b0e1,0x682df21b211b19b0,0x21b28e1772df21b2,0x41b2ac41b21b2525,0xb5e212de11b8e12b,0x22e11b5e1212ac22,0xb21b2424221b221b,0xe16c0e1084df8e11,0xdf0e150e150e14c0,0x1a2df1e13c0e1f64,0x1262df0dfe13a2df,0x3f9d23f1b1b862df,0xdf2b2b5e51b1b9d2,0x84f561df992dfc72,0x2df1262df2e12b2b,0x51b1b1e23f1b1b36,0x182dfd72df2b2b5e,0x2df12b2bcbfb91df,0x5b72df52e155e1a7,0xe11e52b1b23f1b1e,0xfe12a2dfee18b3c5,0x23f23f1b1362df02,0x61df082df2b1e51b,0x2e155e1e72df12b6,0x1b23f1b1e5f72df5,0x24431b31b441e52b,0x1b210105d01b0121,0xb0220e06c1b1b8b2,0x1b228b21b2005d01,0xb6a4df1b9b1b221e,0x41b210eb0129b0e1,0x1b220021b41b4400,0x9d1b07b4282df424,0x2df1b001211001b2,0xb052501b21b1b0f6,0x2b01b2a92df01b21,0xb01b9d01b1e01b1b,0xb07b1b0201b21b01,0x1b21e1b0e2002207,0xb2020201b201b21e,0x1e132e13d0e11b21,0x103e17c4dfeb110c,0xb0e120e1cc0e120e,0xe1eb11eb3e1a0e1d,0xa02021e0108e1ebd,0x9d0eb01b05e10a0,0x2ba1b052501b21b,0x1cc5e1212b0acaeb,0x2020bb20782df22e,0xf1b116c7e1a2cc20,0xe150e120e133e153,0x19b0e15d4df0e150,0xb208fe14a2df1b5e,0xdf11b29d2392df21,0xe2120e1e72df1a72,0xe11b12b9f22b1e51,0xb2b92df1b1b25e51,0xe152e11b1e12b1b1,0x1df0e13f0df0e150,0x2e5882df51b5112d,0x72df1e11e51b21b2,0xfd92df1b6ce72dfa,0x125152123131b1a1,0xdf1213f0df1a82df,0x12a1f1a1fa1f1272,0xf1b82df12151219d,0xa1f22e92df223f0d,0x91df23f0df2552e2,0xf2a1f221e520e12e,0xd55982dfa1f9d2a1,0xe152529d29d29d29,0xe11b2e131b2e14c7,0xe1fe4df0e150e154,0x1b21211fe1911df0,0x9d221b21b29d29d2,0x2112f91df22b1e52,0x5e55e158e126e19d,0xb1b1b2c92df1b1b2,0x1b22e5092df51b52,0x534b2c2e51b1b29d,0xcf72dfb72df2c4b3,0xf1b8b553ff92df56,0xd1b8b58b1b25f525,0xb8b092df1b355d39,0xf5ef4df492df9b58,0x782df4b9b9b0dfe6,0xb1b4b554b372df4b,0xb9d1b1b25f4b25f4,0xb0df4b592df4b1b4,0x92df5f72dfb72df9,0xc62df762df662dff,0xe9d1b1b25f25f1b,0x92df9b0df072df1b,0x5f51b9b0df0a1df6,0x9d882df1b525f1b2,0xdf9d59d1b5982df,0x25f1b1e53d1df59b,0xb9d1b25f25f1b25f,0xb0e133e13c7e19d1,0x190f0e150e150e18,0xb1862df07fe19b0e,0xf90f2b1e51b9d9d1,0xd52e155e19d12b90,0x11e52b1b9d1b1e59,0xdf0e183e1f64df7e,0x2b6e150e150e1fe4,0x2df2b0efe19b2b11,0xdf1b1962df2e147,0x1e2b1e51b9e0df9e,0x4f2b90f1e2b1a1df,0x155e1a82df12b2b8,0xb2b1b1e5492df5ce,0xb1b1b9d2b1b1b2b1,0x13d2e135e19e52b2,0xe131f0e133e13c1,0xb05df91e12c0e10d,0xb3e1333e13b9b1e1,0x112b03fe1eb11dc2,0xdab282df1ab2e12b,0xf1e2b4bbbab4babf,0x2beb2beb1e2b2a1d,0xce1bb5e1b82df12b,0xe2b4b0ebb592df4b,0xb4e2b1b2beb2b1b2,0x770e152b1b2b52b1,0xfd72df773b2b3b2b,0xe21e0220e03c182d,0x92baa22cc2bcccc1,0xc192df292dfaa92b,0x22b72b770073c3,0x2df17a72b727cc22,0x672dfeb710eb0187,0x182dfd72df572df,0xfa02021e0e62df1e,0x2b02b03a1dfa2b90,0x20ecc2b0e200222b,0xe82dff82dfa2b2ba,0x692df212b26f010,0xd01b002020312df2,0x1b2a2cc29d01b09,0x13a1df90fa521b05,0xffe18b0e1084df3e,0xa05051e01862df0,0xdf52e155e1a1f10a,0xdf1e502020550f92,0xb2123252df321352,0x125d219d1239d8b8,0xb252528b28b23232,0xdf505df29b8d0df8,0x229a2df9b285fa31,0xfda2dfaa2df7a2df,0x228b8b28a2df452d,0xfea2df8d0df28b8b,0xa2dfba2df8d0df27,0xe28b26a2df29d2c,0x4a1df28d0df1e28b,0xdf28b8b228b8b22,0xd0df4d1dffa2df8d,0x28b28b228b228b28,0x13c0e13d8e18b28b,0x50e150e18b0e133e,0xf09fe19b0e1cb0e1,0xb3b1e51b331b1b2d,0x155e12b2df13bcbc,0xb35533b2df51cb2e,0x8e16c2111e531b31,0xe150e122e120e10,0x9e1a0e1b53df0e15,0x2e50203030206c12,0x1c2df2208b52550,0x1e02e1205fe19b22,0xe15103e102020505,0xe11e502020550255,0x78e1333e1fd3df33,0xd0e132e16d3df0e1,0x3b0e13b0e12c0e10,0xe320e358e39e131,0x2fe130e19b0e33b,0x1e21e31e17b2df13,0x35e12133e123b23b,0xa44df7e13b23b27e,0x6c0e1c44df0e155f,0xe150e150e16c2e1,0x2df1e13c0e1074df,0x221212fe16c2df4c,0xb2df9b65e5223636,0xe19b2b49f62c2dfa,0x25a1df22b1e52e25,0x50e1516c1e14c211,0x5d1df0e17c0df0e1,0x11e562621e56c511,0x4df21b44df4c4c1e,0x14c516c4c224c1d4,0xf9b2df14c14c154c,0x16b2df5b2df15c2d,0x51216c17b2df1121,0xe17c0df1bb2df121,0xf22550e236c36c20,0xdf861dfcb2df7c0d,0xf27c0df2552e27c0,0x6c226c556c226a1d,0x120e108e152526c2,0x2e16c4df33e1303e,0xe13b0e120e120e13,0x4e13de131133e1a0,0x1020202021e01e12,0x3030305e1db2df13,0x3309b33053302330,0x335e12103e1303b,0x1ab8e11e20303033,0xd0e132e1c84df0e,0xe1c05df91e12c0e1,0xdc33e1333e13b9b1,0x2df1311303fe1311,0x5bbbbb5b1e31e1bb,0x2b39b7a1df883b9b,0xfe15b133e122e3,0x2e3239b885b00fe3,0x2270e23b0e20e15,0x2a0e29be20e0221e,0x21010905df020121,0xb43b42002ce4df0e,0x12129b8842e20023,0x22022a8f2321030,0x2020229b2202022e,0x889b3e20f5f0e01e,0x100c2df2fb2df29b,0x202022022121220,0x220503e230203020,0x3c0e1cb8e1200f25,0xe150e18b0e133e1,0x9fe19b0e190f0e15,0xdf0f0df1bbc2df0,0xb90f90f2b1e51b0f,0xf2e155e10d2df12,0x90f1b1e53d2df519,0xb2b3b2b771e52b1b,0xfc2df1e090f2b773,0xccc1e21e0220e03c,0xdfaa1e9aa22cc2bc,0x70073c3c1d2df2d2,0xb22002db2b7db2b7,0x1ec2df17a79727d,0xc2dfdc2dfeb710eb,0x2023e02b00fc2dfc,0xb02b0dbf92b90fa0,0xecc2b0e200222b2,0x1d2df2d2dfa1e9a2,0x41df0f31df01010,0x20412df204d2df2,0xf01b00f0df01b002,0x1b0501b2a2920f0d,0x17001e1dbf90f952,0xe0f43dfe43df001e,0xa0e091f21e0f1f59,0x2df101330011a0e0,0x2df29e00c000e16d,0xa0e07d2df21e08d,0x7130f11011011a0e,0x1007171212101011,0xb1212101ae0100e,0xe130111e27e010b1,0x1d43df0e1763df02,0xe1f1f51e100e100e,0xe1f53dfa1e191f21,0x7e1ad2df101eda1,0x2c21e09d2df29e01,0xe1007fe1a0e0a0e0,0x3e11e27e09e19e02,0xf2e102e1303e1cb0,0xe1d43df2e1263d,0xa1e120e150e100e1,0x100e1eda1e1063df,0xbc0df29e0107e1cb,0xe1a0e0a0e02c21e0,0xcd2df101e1ade105,0xa0e020e026e02e1,0xe11e27e09e100a0e,0x2df0dfe1cbd13df0,0x5b2e01cd2df3e10e,0x5bdd2df20fd2df2,0xf2ce1cd0dfde1a0a,0xc202020512df20cc,0x1010cb0e01010a2c,0xf0e01b3e070030e0,0xe08b2e05d2e0493d,0xa3dfa1e020e020,0x1e0cb300104afa1e,0xe0ce2df01013e011,0xe0a0e0a0e020e023,0x1e03773e2df37032,0x1e2df0377a373232,0x2001ea1e29e029e0,0x3d71e2026e02e2df,0x102e13303f3dfcb,0x3bcba13da3b12121,0x73300371e130e1cb,0x15e2df7cb3cb7323,0x10120a0a02022e01,0x6e2df21cb1a1cc12,0x2cb202020612df20,0x117c4df154df2e1a,0x50e14c0e16c8e10c,0x1874df8c1e14c0e1,0xcbee2df1e13c3c1e,0x4e18cde15e2dfbe1,0x221ecc1e21e02210,0x2df103e1aa1e8caa,0xf07b0df08e2df0cd,0x9c04b21e2df07b0d,0x8ca8c02ba4b09c2,0x2df22e1cc5e1212b,0x2cc2020206cf209e,0xdf05fe1484df2e1a,0xf1e18c02fe1cbfe2,0xf7b0df7e2df1cd2d,0xc9c5b4b4e2df7b0d,0xdf12b8c8c2b5b4b9,0x4b2e1bf0df5e1ae2,0x2b4b1af9c9cbe2df,0x2b4b9c2b2b8c8c,0x4df0e01b3e030e04,0xf7b1e020e028e03a,0x103c0df9b1e09a4d,0x2df37032e03010e0,0x7b3732321e03472f,0x23e0101021e0347,0xdf0e020e020e020e,0x7ba1e29e029e08e2,0x3e132e11e27e0a7b,0xf2e18b23e1de4df2,0x30e1cb4df2e1ad4d,0xf1e120e150e120e1,0x13af9b1e19d4dfb1,0x1f04fe1cb21e123e,0xf121002200220e1b,0x2020221e02e1ae2d,0x2b1f8e21e1010202,0xe25e120e101e1a0e,0x2020220220de2df0,0xf2c2c03302c2c41e,0xb0db4df2c2c0ee4d,0x308b08b22c02c28,0xdf51f2c2c9b08b03,0x496f9b2c3b2c0305,0x2df346e2df0e302c,0x332c42c3232c43f,0x9e2df32c451f3430,0x202ccf04b0be2df,0x3b2e2df004e0df0e,0xde2df222c2c207b0,0xb51f4b3b24e0df00,0xc3b22c2c240f2c23,0x52e138e131102022,0x10f2df4e1cb3b7e1,0xf332f2df2e11f2df,0x2c2c9c9c2c2c3e2d,0xde13b9e13bcbcb3b,0x2df9c33f2df2c1cb,0xb2ccb3b33b33b391,0xf2e10c2e130c2e13,0xe14c0e16c8e1d34d,0x74df8c1e14c0e150,0xa03df3e13c3c1e19,0xf2dfdf2df11513df,0xf2df2e1b03df2e1e,0x1003df0e160f8e1f,0x8c0e173f0e113f0e,0xb103df171e18c0e1,0xd5b4b5baf2df1e45,0xb2b5b4b11f2d11f2,0x47473e12b2b1e8c2,0xdf17ab72b72d74b7,0x3df4b2e12d5e1203,0x8c42b4a12df2d430,0xdfa03df2b4b2d2b4,0x3df11cb825df513,0xf160f2e1603df11b,0xf8c173f113f1803d,0xf0e1903df8c1213d,0xdf7f2df6f2df5f2d,0x2df1e60f503df403,0xe13f2c73fcf2dfbf,0xf013dfdc8c2c73f1,0x8cb61dfa61df813d,0x5f2df0e1313df1dc,0x60f60f703df6f2df,0x3f13f13f73f8f2df,0xf8c9a1df113df8c7,0xdf160f1d03dfc03d,0x18c10e13f173f5b2,0xfe03df73f16d1df,0xf8c60fb12df13f6,0x8c73f13f8c8c5cf6,0xc13d13d2e13d13d1,0xdf3d3d13d3d12c12,0xf413df7f2df11f03,0xf13f2c9f2df60f60,0xf1613df1edc2c13,0xc1dc1dc113f12c16,0x12df13f60f713df2,0xdc2cdc2c1edc2cc,0x1e0c63df7001030e,0x863df0e0e23df1,0x1f54e0343df243df,0x63dfa1e091f21e0f,0x70e070e0eda1e01,0xb2e055f0e04c4c2e,0xe08b21e0dd21e08,0x1e01e71e070a0e0a,0xe2de01b3e01e71e2,0xa13df200a0ba0b1,0x5d0e08b0e01e26e,0x70e030e0101030e,0xe08b2e05d2e06c2e,0xe0a0e08b21e0dd21,0xdf14e010e07010a0,0x43df243df0010363,0xe0a0e020e053e03,0x71e21e01e71e070a,0xe29e025e01b3e01e,0x26e0e13df2001ea1,0x772e130373e11e20,0xd7270403030700c,0x7016f2c72701c0df,0xf71e10e03b770db7,0x71e21e022771e130,0x1177ab0e7a722575,0x121712102e101100,0x21e0170e177a7177,0x1cc1210120707020,0x202020420421ab1a,0x3130f6e13101a2cc,0x423df7e13130f0e1,0x2c781f6373681f71,0x4b555d0df5723df5,0xbab3b79af2c523df,0xe130f1e13b2bdb7d,0xe120e100e125e102,0xafe130f0e1a0e150,0x54b76742e1423df0,0x1e1ab6e17ab72b75,0x62b67cf55623df4b,0xe2330054b52b66b,0x322bd2df2008f3df,0x206c222e13032113,0x1e20dd1e20203030,0x20e09b220db2208b,0xdf0e200663df0202,0xe20e1421e122d23,0x1101140e242e2525,0x1412121011003e12,0x202021e0120e1224,0x6b17b12121012020,0x711e202020220221,0x3070179e1334df1,0x9c0df11f7270403,0xb770ab7702c5b727,0xe120e108e172e13,0x11a0e1ab0e120e15,0x1923df171a05fe10,0x2704b2704070402e,0xe170ab7702b7702d,0xa2cc202020420429,0x71923df5e1233df1,0x4b7c23df2d5b7474,0xfe12b7ab75ba23df,0x23df4b9e1cd0df14,0xcd0df42b48cf2d4b,0x4e131712b4b2d2b4,0x4070171e16d2df10,0xf04df11f72704070,0x770ab7702c5b7270,0xe108e172e105e12b,0x1ab0e120e150e120,0xcc2e10ae100e1a0e,0x2021e02e171a5e1,0x2020420429e10707,0x101cb172e1a2cc20,0xe7177e1cb174e13,0x5ac0df5757747373,0xb0e7ab0e72c5b775,0xdf71e1763df04e13,0x150e120e103e1323,0x8fe1a0e1ab0e120e,0x9e12e7552e72e170,0x54b52b6464645544,0x12de131013122e1,0xe20dd1e202030302,0x3e19b220ab2208b1,0xe150e127e120e10,0xe109e1a0e1ab0e12,0x20202021e02e12a,0x22402202200e29e1,0x3300ad2df1011e20,0x403030700c776e1,0x2d7270534df0d727,0x3b770db770434df,0x170e2df01100110e,0xc7120100130f0e17,0x703e1a71771271c,0x230f71e11e7d13df,0xe72257571e21e02,0x1e0170e177a0e7ab,0xcc12101207070202,0x2020420421ab1a1,0x3e10c00c711a2cc2,0x54c04c06c06c04c0,0x33df25041f5a33df,0x174dfa3c0e1f4c3,0x30f533df113cae4f,0xf2df11f63dfd63df,0x1101130f0b7f2df5,0x23df171b33df1717,0xe1a1ab1215121014,0xb221e51e21e0221,0xe3f0bc53df933dfa,0x262df1143df101aa,0xa0a05021e0362df1,0xc5cc125210e01220,0x7f0bf33df1a0b21c,0xf12df50733df2a15,0x3df7070525202020,0xdf143df08b3ced83,0x3df204c0e04c0084,0x3df241f041f41f04,0x63df633df7a0a043,0x3df7223df6f2df7e,0xc220027cd2df0092,0x2df262dfa7ab727c,0xcccc22002862df36,0x21e0a46fe33dfa2,0x8f20c33df20a0a02,0x30e0a2cc2020209,0xe06c2e053f0e040e,0x7b0e08b21e0dd29,0xe0402010e0109b0e,0x47471e21e047471,0x50e023e0101021e,0x25e01b5e020e020e,0x27e0a7b1ba1e29e0,0x33e040e040e01e,0x55f2e08b0e04c4c,0x7b0e08b21e0dd21e,0x10e012e0407b0e0,0x47471e21e067472,0x10102ce01b3e014e,0xe0f1f51e091f24e0,0x1e21e020e020e020,0xf72c01e27e0a61b6,0xdf02c77d2df0434d,0xfddf1ff1f287f563,0x8b0e1f433df333d,0xff0df08b0c0f0c0f,0xff0dfaf4f09b4dfa,0xc27dd2df00a23df7,0x2523df7a43df727c,0x33df0202a7ab7200,0x62df563df0433df3,0xa1e0b62df562df4,0xf20091f2cc2cc20a,0xdfa2002a2cc2b13d,0x300110202a0cfb43,0x30e08e13d101003,0xd0df29e00c003d0e,0xa0e0a0e0a6f21e04,0x130f11070e011011,0x771a712121010117,0x3dfbe0100e1001e1,0xb2df100e1f43dfe4,0xe0a0e050e028e01,0x1a1a12121010e0a,0x2e13032111e27e,0xb0e233005d0e28b2,0x305d320206c6c228,0xe250dd525208b220,0x9b2206d4df2208b0,0x3df230f211211011,0x2e122f52df21107,0x27b1153df1215121,0xa2df0e2863df2002,0x5021e0120e122006,0x21e5220e11e02020,0xe011a0e2d53df2e,0xe210b10b21512511,0x2020220250053df0,0xdf3e13130f4e1525,0xf94df1643df11b33,0x3df6e51b437341b7,0x7dbab3b7cc0df5a4,0xfee130f0e13b2bdb,0x3df130f5e152e130,0x543df1443df3e1b3,0xe57474d13df102e1,0x22e1ab9e17ab72b1,0xa0e150e150e100e1,0xe5453df51142f0e1,0xf106e11e541b41b1,0x87f51e0559e0084d,0xf100ffe1a0e0a0e0,0x50e056e01e1143d,0x62df0e100a0e0a0e,0xe150e100e10ae18,0xe57e011a0e1a0e15,0x63df02c430342c01,0x6cc33df733df53f9,0x5df91f953df28b0,0xdf08b8b91f291f04,0x5d355f0308b8ba13,0x5f0ff4df7b9b08b0,0xccf00b23df49b7b4,0x1f2623df4453df44,0xdf42002291f491f9,0xc33df733df7b4553,0x762df662df963df0,0xe091f291f02c62df,0x7b07be13df0055f0,0x53df2291f91f20,0xd1df653df7b255f0,0x1f91f2f1ff1f27ba,0x3711020291f7b29,0x3cd33df833df2e13,0x1f58b08b030308b0,0xb08b8b91f250dd5f,0x7110119baed0eda9,0xfa1ab121512102e1,0x62df0e1d33df833d,0x120a0a05021e018,0x5091f21ed1a15151,0xb7a0525202020f1f,0x174df1ea0ab7a0d,0xdfada2a07b08080a,0x9b4dffba2a0215,0xb79b2eaf6f900eda,0x22002ab7ab77a00a,0xaba17aa7aba727cc,0xe0d62df0ea01ea17,0xa10aa00a00a02021,0x1ea2cccc2200200a,0x21ae3fa11eabd1df,0x2200200207b207b,0x25a22a22a2200220,0xb2e13737110e05a2,0x31f43734ab73caba,0xb70c0df0dabab2c7,0xf9aba9b7b8f2c0ea,0xb073b9baba97d05d,0xb2b330733abebdc2,0xd0dfa11a711dc2ba,0x11eb1eb14142e17c,0x1ab0e1abab2ea11a,0xba7aba7ab7ab7474,0xb07cd0df2bab2b7a,0x53dfcd0df2b07abe,0x2b1aba1bb1bb1411,0xf2b11ab2b1cd1df,0xbb4553dfdf0df113,0xeb0422b47b4a49cf,0xb5eb22baababa042,0x70e070e00e152b2e,0xe00a0df29e03c2e0,0xe0e05df91e033f21,0xe010109b0e0cba1,0x1e71e070cb0e0ed,0x33df0101e71e21e,0xf3e0823df07010e0,0xea1e28e0a7e0e62d,0x10353df0253df01,0xe200fe0bc2df010e,0x3df9e10a052e0201,0x51b1b8a87b1ba1f3,0x9ba2b0df5b43df6e,0x3c1c43df19ba9a9a,0xa1b2e1f33df0dfe1,0x1943df11ea1e5a7b,0x653df54e1a7e102e,0x502e121a1b7ba1e5,0x2df01ed152e1511e,0xf78d2df0534df79d,0x43dfa33df550f04d,0xec0df0dd041f41f0,0xf1f91f2dd0ec0df0,0x7f0215dfa12f08b,0xd2df00c23df712fa,0x522002723df5577f,0x43dfa33dfa7ab725,0x5021e05a62df5500,0x1df5a2e50020a0a0,0x53dff1f753df25dd,0x520202f1f0f1f508,0xb1ed11143df2e152,0xa0563df50552e08,0x550963df51ffe1a,0x143034101e50202,0x8b00e8b5d0ed0103,0xd5dd8b8b08b03010,0x5df1b9b01e8b50d,0x1b440049b1bcaf06,0x8b48b44004373df4,0xdf473df7b4673df4,0x8b2e0f62df1b0573,0x8b8b07b07b08b0,0xb1bfd1df1b7b3e8b,0xb08b08b08b8b08b8,0x1ed02e13033111e8,0x30308b03cb73df1e,0x9b08b250558b08b0,0x31130119bacb0cba,0xf313131313102e13,0x3df01e1c73dfb73d,0x3df03030d73df0d1,0xdf00e501e0df2a7,0x123b0cbacb03ba1e,0x73df21cb1a151510,0x25202020222df50e,0x73df11d13df13315,0xdff73df33873dfc,0xbcbcb3b1e0df551e,0xf313131313132e13,0xcb13b1515131083d,0x2df53183df1e0df1,0x35cb53b33b33b332,0x13303310bd0df37,0x707d3df710177033,0x3b7702c2700d2703,0x370e37330e03b770,0x20e372e31e03370e,0x3030e03370e370e3,0x7071e373e3002e,0x70770205b2330307,0x3b3ba2cccc230030,0x330330383df2d33a,0xe303a23b203b330,0x2e312e311031181f,0xf1b1711b81f70e31,0x755b2c7381f32e3d,0x30e3b70e3b72c5b5,0xe3733983df30303e,0xe320e3cc2e30300,0x6b9e31b7e3a0e33b,0x75b5b2e381f371b7,0x5b1e373b73b5b72d,0x1b3b1b3b3b5b1b1b,0xb6e3483df81f333b,0x3101e33b5b3b5b33,0xf710177033017303,0xb2705b270470704d,0xe30e03b770ab7705,0x22683df0e71b0e70,0xe722775b71e21e0,0x737330e030a0e7ab,0x7a37377373230033,0x37030707070783df,0x22002070770205b2,0xf5b42aababa25b5b,0x5b240240420883d,0x34df0e71107a25b2,0x71e31711778b7072,0x414df71710e70e31,0xb0e75b75750e7477,0xe3770703e73b0e7a,0xe75b727270303270,0xe3737a0e7ab0e720,0x373737373e3771b0,0x345e75b7370e33e7,0x441b6b1b3b1e5b43,0x443443443a83df5b,0x70c00c7101e5b35b,0xc6c09d564df4c6b1,0xb4c10011b4c4c006,0x250524c06c4c06c1,0xca4c0274dfa3c04c,0xdf2a3df3d83df773,0xb9f2df8f2df773a3,0x71e2df00783df736,0x727cc220026b71b7,0x1e0220e00e1ba7ab,0xf83dfaa221ecc1e2,0x1b00aa56f6be93df,0x26c6c06c04c0e00e,0x200220a0a1b0201b,0x6b1ba2cc1bcc1b0e,0x6c20e83df4c6c2a,0xa2cc204c26c026c,0x112e03d11e033001,0xe03d0e030e030e0,0xe023e0d84df0101,0x33e030a0e0a0e02,0xce0375e31e0371e3,0xe01b0e0593df6e02,0x20e020e05d2e08b2,0xea1e23e0a0e0a0e0,0xe2026e0693df2001,0x1b70e3111b4e3131,0x338b3031b1b1711b,0x3e94df31b3110311,0x71b5b5755b1b731b,0x1e33b1b1b73b1b1b,0x31bee31b0e33e2df,0x3df371b71b1e33b3,0xf300e303193df309,0xb75b5b2e31b3a73d,0xb2e37373b73b5b71,0x31e1b3b1b5b1b1b5,0xe31b0e320e30300e,0x93df1b1e33b0e3a0,0x1b5b1b5b31b6e38,0x10114e010e0701,0x11008b0e0194df1b,0xe053e05d0e01100,0x1e71e0a0e0a0e02,0x1e71e21e032e07,0xe22e01b6e02ce01b,0xe05d2e08b0e01ea1,0xe0a0e0a0e020e020,0xb1e2026e0993df21,0x8be84df2e8b5d3e8,0xe2df693df883df7e,0x893dfa83df383df2,0xdf3e8b483df552df,0xd0dfa5fa93df0d0,0xf072df993dfe83df,0x3df0d0df3e8be13d,0x1e8b0d0dfaa1dfb9,0xf2e1dfc93df0d0df,0xe312e3133e8b0d0d,0xf84dfab171abab70,0x5bab70d5b2c73ab3,0x97f05df9ab89b72c,0x2e38b3033b9b3ba,0xace3a1e3dc3ab0e3,0xb2e3ab37ab7ab4e3,0xab873ba5b7ab75b5,0xd5b1e300e303ab37,0xa3e1df883ba5b2d2,0x3df31f331b2e3ab3,0xa00e301e33b6e3a9,0xe0373cc2e323a88,0xe00f4df3e070e07,0x1e020e023e0094df,0xb0e0cba1e0015df9,0xcb0e08b0e030e08,0x701e71e21e01e71e,0x583df032e0c83df0,0x8a1e28e0a3e029e0,0x2001b2e0793df0a8,0xe08b1e026e0b93df,0xa0a022e0201e25d4,0xba0e811b1ba3b1b1,0x51b1ba2e1b1a11b1,0x5df91b89ba1b1b5a,0xb1b0acb9b1ba9811,0xdf0e1b1108111b88,0xb882e1b3baaab6b4,0x1b783871ba88a2e1,0x7f0e81b1ba1ba1b3,0xa88a1ba1ba1b1b89,0x1b0a1b808393df1b,0x2ea1b8a1ba2e1b88,0xb81b1b8c93df0e1b,0x28082881b897f881,0x1b281b821ba88a08,0x2e13037111bbd81b,0x8b03caa3df1e1ed0,0xb250558b08b03030,0x119baed0eda9b08,0xab121512102e1711,0x5022e01e1aa3dfa1,0x51510120edaed0a0,0xdf50ca3df21ed1a1,0x1fe1525202020422,0xba5e51b1b1e81ba0,0x3c1ba3df19ba1e99,0xe9a1e5a881b12fe1,0xe1a00fe1ba3df1a1,0x2189981e5da3df54,0xed152e1511e502e1,0x6c6c6160c20c6121,0x4c226c26c26c2123,0xc4c26c66c122164c,0xf63c24c252524c26,0x3df5b63c64c2374d,0xc3df6c3df4c3df0c,0x2dfbf2df5baf2df7,0x3dfeb3dfcb3df6cf,0xb6db3df4e2df22fb,0xdf24c4c2266261b1,0xdfc51df2c3dffb0,0xc68b24c1e20e1bfb,0x2dd6dd6b220e6c66,0xc3df3c3dffb0df62,0x2fb0dffb0dfb5f65,0xe26c224c0e20e1b2,0x4c22ba1df2fb0df2,0xc64c1b0e26c664c2,0x3df4c6c21b61b624,0x4c26c626c26c221c,0x5df0c0ceb4c24c26,0xdfe24df0c0b5e182,0xc66c0b6c60c0bf24,0xb4c6b50b56b0c0b4,0x13cac0c0b0cac3c0,0xdfdf2df1130c3eb1,0x162e1eb11eb11ef2,0xe1eb1eb1eb1eb1eb,0x3df0b30f223df0b0,0xf0bcb3df630b36bc,0xbe0f6b0d0b0d6be0,0x13bacdb0bdb0c3b0,0xb223df0b0e1ec3df,0xcac6b1d1d6b6b666,0x10b1cc3df0bac0c0,0xf0b501df10b6b2df,0x3df6b10b10b1501d,0x6b66b6522df6b6dc,0xeb0c0c71d6b1d6b6,0x9e13dd34df7730c3,0x7711b74df1710ceb,0x6c70c4f24dfe24df,0x75eb570ceb4c76c4,0x3c70ceb0c73ceb4c,0xdff2df1130c3eb11,0x5e2df110c7113eb3,0xb0c1eb1eb14142e1,0xd3df0e70e10ceb1e,0x2fdb3df343402f2,0xf0dbb0dbb2cfc0df,0xcdb0c3bab2cfc0d,0x474770e1713babdb,0x3df7ab7ab7bb72d7,0xb7b2df1414d3df3d,0xf1ac1ab12dbb2d1b,0x22dfbb45d3dffc0d,0xab0cbbab40c4ab46,0x330303d0301e30e0,0x3340e340e3433121,0x40e38b0e3005d030,0x301340e340e320e3,0x3030e01e33d01030,0xf23301e343e3002e,0x402c237040121002,0x4403b2403b2400d2,0x205b27030330040,0xb22d2d2300304044,0x3b203030330331e3,0xf02f3e30e10e33b2,0x31e1338b23e31f4d,0xe320e358e3034df,0x1121133119b0e33b,0x32e1333d02f111e3,0x2f233133b1313131,0x3d3df727a2df2720,0x1e32272df114d3df,0x20e10e323b23b1e2,0xe3b22c20d20d22c,0xb122110e3110e3b2,0xdf02f3313b13b21b,0xe1013b23b26e38d3,0x1e21e022334df17a,0x177eb0e7a7225757,0x173e171a0afe100e,0x14de1070702021e0,0xe10d0e12c0e130e,0x204204211db0e13b,0xe32c2e3a2cc2020,0xe3134df0e32f4df,0x2e35d2e38b0e316f,0xf3e39b0e33b0e38b,0x33b3e316f5e36e2d,0x2c4372df45d3df1e,0xb383df2e340e16f4,0x32c16f16f2c43b43,0x16f31e3b1e38d3df,0x11e30e3b16f3b3b3,0x4df31e1332e11e31,0x3b0e38b0e358e3d2,0x132e13113119b0e3,0x119d3df313131313,0xb23b28b28b223e32,0x3b13b18b12131323,0x3737118b28b27e31,0x78b4cb71e13eb2e1,0x75eb578b2c8b7343,0x9b7dcebdc79beb8b,0x12c14142e1711711,0x3dfbd3df3d13d12c,0x2c7474323df711cd,0x1dd3df7dc7dc7bb7,0x2c1dc1dc1bb12c14,0xdc4722dfbb4ed3df,0xc2e1dc2cdc2c4dc4,0x2e10c2e130c3e130,0xc0e16c0e10c5e10c,0x10c0e13c0e150e10,0x1423df11fe130c3e,0xb81f630b3681f0b,0xb0c3b0b2c4b1e52c,0x23df3e13b2bdb0bd,0xc2b4b554b6b666b4,0xdf5e10e3df12b0c0,0xe3df4b1e10c11af0,0xb66b62b6822df551,0x330331015e354b52,0x3014df30300e3121,0xe3dd2e30300e343,0xe3139b0e33b0e32,0x1481f5bce31b9e31,0x5b381f3373df415b,0xb43b5b2c455b542c,0xe341b46b3b43b5b3,0xb5b481f45b5b81f3,0x5b1b1b5b1e343b43,0xb7e33b1b3b1b3b3b,0x130e131e13b5b3b5,0x2e135e1333e1331e,0xe130e130e132e13,0x81f0b07fe1337e13,0x8a2df81f4e3df81f,0xe31e10e3df181f0b,0x1e1311e3b5b555b1,0xe3b0b2c5b1e52c0b,0x5b0e131e10e3b0b0,0xe3df4b331e13b2e1,0x4df3e355b55b6e33,0xe32c33114df0e3fb,0xe33b8e38b0e39af0,0xaf1e3652df7e39b0,0x3df4b4b1e3df6e39,0xf2e32c9af9af2c62,0x2c4b4b2c1e3b483d,0xaf33e3b1e33e3df3,0x1e30e3b9af3b3b39,0x30e133e130e136e1,0x30e130e130e130e1,0x1e3b1e8b1e30afe1,0xe38b331e13b6e131,0x430c326c6c41e8b6,0x30c32eb4dfe44df4,0x20c2ff3dfef3df44,0x20c2384dff44df0c,0x10c2e04dfd04df0c,0x520c20e1814df41e,0xc40c20c43c24c252,0x3df1130c3eb113,0xc43e14112113eb3d,0xeb1eb121eb16c116,0xd6b1e234342e20e1,0xbdb0c9b6b220d6b0,0xc7e20e1219bacdb6,0xb4c1221410e20c2a,0xc226c216b16b14c1,0x2101bb2bb2424226,0x26e13136e1221e02,0x25250e20e1914df1,0x9e1001fe140e242e,0x20202021e0123e12,0xe120e130e12de10,0x2211db0e19b0e12,0xcb3cb31e20202022,0xb3cb3cb2e3cb3cb3,0xdfce3df6e3df3b33,0xf338e3df823df572,0xb0dfeb0dfb6f583d,0xbca1df0ecb3bb6fe,0xdfb6fa8f339e3df3,0xbcb3bb6feb0dfeb0,0xb0df3de3dfb6f3bc,0xb3b33b33b3922dfe,0x273b73b70073bcbc,0xccb7797a23b72200,0xe0672df07e3df3dd,0xda1df93bcba02022,0xccc220023b3b03b0,0xae3dfbe3dfa99a2c,0xfdc2dfaaf00f3df0,0x22df20ee3df2cc2d,0xf030fe3df002020a,0xdf0b6f2a2923028,0xfcb9eb0df2b6f0eb,0xe136e1ca1dfda1d,0x8b0e130e18b3e1ed,0xe1dc0e19b0e150e1,0x6f3df1e15f3df07f,0xc683dfa01dfa01df,0x12bdcdc2b2c9c9c2,0x9c7f3df2c1e1dc6e,0xbdcdc2b2cb22df9c,0x3df0e12b2cdc2c2,0x3dfbd3df1130c11f,0x16c0e15f3df0e1cd,0xe14c0e150e14c0e,0xdfbf3df113c0e18c,0x465b0b170efe1cf3,0xb11f6b5b0b5b640b,0x8c8c2b0b5b4b11f0,0x767473e12b2b8c0b,0x3df17ab72b71d74b,0xf3df4b2e12d5e19f,0x66b62b6c22df6b6a,0xe34df6e12b4b1d2b,0xf2e10c1130c3e1cb,0xc0e15f3df2e1c74d,0x14c0e150e14c0e16,0x4df1e13c0e18c0e,0x5fe1a04df5e1cb9,0x345b004df171e18c,0xf2d5b4b5beb3df34,0xc3b2b5b4b11f2d11,0x23df173e13b2b1e8,0x7d8f4d8f7204df49,0x9c2d9c74b4b783df,0xb78cab8c72b2b4b7,0xb2e12d5e1304df12,0xb4d22df2d4404df4,0x3e12b4b2d2b48c42,0x4df09fe1cbf34df,0xf1923df18c03fe1b,0xbfb3dfd8fd8f104d,0xc8c2b5b4b9c9c5b4,0xf0df5e1504df12b8,0xf9c9c604df4b2e19,0x2b2b8c8c2b4be22d,0x4012120e02b4b9c,0x471b4474e31010cb,0x2005d040226f3df4,0x44722475b4228b24,0xb030129b4474b0df,0x37330e030331010c,0xb373473732300337,0x7704012105b23307,0x2405b2405b2405b2,0x704040204df4405b,0x40440205b270303,0xf05f3b25b5b22002,0x2020420423b4b0d,0xf5b3e132e15b25b2,0x5d39e18b23e13f4d,0xe120e150e18b21e1,0xb5e12119b0e1b1f0,0x725b2b1f05fe1cb5,0xf1304df1729a2df2,0xe25b223322e1504d,0x21e1312b1f23b5b0,0x5b5b25b25b25b25b,0xe131e13b5b5b2b1f,0x3804df5b5b25e120,0x5b25b232325b35b2,0x4df2c2c40e32c2c4,0xb8b47f3df2c2c44f,0x2c38b48b5b2c42c5,0xc9b48b8b2c4335d3,0x4df339b3b2c451f2,0x42c343434332c4c0,0xdf51f3432c42e32c,0x23df44b4604df404,0x43bd0df3442c45bb,0x2c5b451f43b883df,0xdf33804df5b5b2c,0xc5b3b51f4b3b5bbd,0x2c3b5b2c2c5b40f2,0x3dfcb3d71e35b35b,0x10113d1835df113f,0x1acb1cbcb1212c12,0x2022e011a04df0e,0xa02022e011cb0a0a,0x1cc121012cb0a0cb,0x2df20c04df21cb1a,0xe314a2cb202020f2,0x1412ff3df40e3121,0xb28b21e3124f3df2,0xb4cb29b48b252528,0x2e34343323349b2c,0x4dfd04df34343432,0xb2d23df2772df2e0,0x3b8b0e28b28b2338,0x28b8b2233220ecb2,0x38b238b23bcbcb3b,0xe137e18b28b23232,0x8b0e150e18b0e138,0xf0afe19b0e1cb0e1,0xc4b4b983df33014d,0x13bcbcb3b4b4b9c9,0x32df9c3114df4b9e,0x3bcbcb3b33b33b30,0x30c3e1cb054df6e1,0x1e1584df754df1e1,0x16c3e1cd3dfbd3df,0xe14c0e150e14c0e,0xb614df1e13c0e18c,0xb365b0b1711fe1c,0xb5b4b1e55b0b5b63,0x13b2b8c0b8c8c3b0,0xb72b7554b767473e,0x2e12d5e1214df17a,0x32df55314df4b18c,0x4754b52b66b62b61,0x178c4df04412174,0xe3470707478b2441,0x475b427240303270,0x79b4474b0df44724,0x71b0e37373317331,0xb41e373737373e34,0x4545b40e74414145,0x470e45b0e45b0e45,0x447475b4770e3737,0xb1b3b1e5b4334747,0xe5b34343443441b6,0x3e1dd3df0e123e11,0x15d34e1333e1cb5b,0xe120e150e18b21e,0x1cb5b5e19b0e1b1f,0xa2df5b745b0b07fe,0x3341e1214df170ba,0x1314b1f43b4555b4,0xb0b5b5b1e55b0b1e,0xe13b5b5b0bb1f5b5,0xdf0e5b5e15b0e131,0x35b35b5b35b53514,0xf42c42c2c455b55b,0xe3ed3df42c49c4d,0xb48b5b2c42c5b8b4,0x451f2c9b48b41e38,0x14df0e34349b3b2c,0x2e32c42c34332c47,0x45b44b4314df3434,0x83df43ce0df3442c,0x5b2c2c5b451f43ba,0x5bce0df33514df5b,0x40f2c5b3b51f4b3b,0xb35b2c3b5b2c2c5b,0xf3df6e1735df1135,0x7e13b5e152e13111,0xbcbcb3b1e51b331b,0x3553714df509fe13,0x111e3111e531b31b,0x2df4ac4df4ff3df4,0x331e10e3ad3df4bd,0x48b8b5458b8b48b4,0x1319b1bcb4cb1b9b,0x1313131313113113,0xb4334411814df313,0x18b8b4cb43b48b48,0x1cb13b18b18b8b13,0x38b38b38b8b38b8b,0x3e13254df6e11e8b,0xe1854df0e131d3df,0x150e16c7e19d3df0,0xe13c0e18c0e14c0e,0xe16c00fe13a14df1,0xdd6b1e234342212d,0x6b5c8c9b2b22dd6b,0xb22b6e23e19b2b5c,0xb6c22e12d5e1212a,0x48c26c424b26c224,0xd2e13d13d12b22d2,0x13d3d12c12c13d13,0xf23df11c14df3dcb,0xffd0dffd0dfd14df,0xcb2cc8fc8f2cb83d,0xd0df1024dfcbdcdc,0xc1dc1cb1c8f12c1f,0xcacfc8fc8f124df2,0xb2cdc2ccbdcdccb2,0x13d13d2e1cb13d1c,0x424dfcb13d12c12c,0xd0df624df033df11,0xdf2cc83dfed0dfe,0xbdcdccb2cdc0dfdc,0x12c1ed0df1724dfc,0xdf2c1dc1cb1dc0df,0x2dfdc0dfdc0dfa24,0xdc2ccbdcdccb2c33,0x2db7db77007cb2c,0xecb7a79727db220,0x22e0872df0524df,0xcb0ea1df9cbdca02,0xa2cccc22002cbcb0,0x10824df924dfa99,0x24df21ec2df341df,0xdf002020432df20b,0xdf017f0ed0df0c24,0xdc0df02c2a292ed0,0xa1dfdc9dc0df22c0,0x131131133113311e,0x1313131313131131,0x8b70e33d7ed71e13,0xeb575eb8b78b41e3,0x9b3bcb7cbcb9b78b,0x72df11f24dfe24df,0xb73b7bb72d733479,0x1bb1bb131034df7c,0x134dfef0df1cb13b,0xb33b33b3532dfbb3,0xf4c0c4c123bcbcb3,0xc2913df4c14c325d,0xf934df634df5b0b0,0x5b103dfd15dfc15d,0xc3df0b503df403df,0x2df22104df004dfb,0x20b1b1b0b2d3df7e,0x34dfd7f21d1d2266,0xc236c6c0bd7f29f7,0xf4c0bca2dfba2df4,0xc26c4c2573df473d,0x4df4c3c24c252524,0xe20e1b3c4c4c247,0x28b24c26c0b0e6c6,0xd7f0b22dd0bdd6b2,0xf59f0ba34df834df,0x7f7e20e1b22d7fd7,0xe20b60e2fa1df2d,0xb0b1b0b24c0b4c1b,0x1d2626226c226c21,0x25df3144df441d2,0x13df703df44035df,0xf40c2100c01236b4,0x41b448e2df00204d,0x44df4244c220026b,0x5d06c08b26c27b42,0xe00e1b1212306c0,0x8b24c2005d06c022,0x9b7b22dd6bdd6b22,0xb6bf6b7a4df344df,0xdf1006c26c6c09b7,0x73df473df0012e74,0x4c052504c26c4c05,0x3c04c2574df03c2,0x6c06c6c0e00e1b0,0x7b07b1b0201b24c,0x24c1b4c1b0e20022,0x6c206c21b6b1b7b,0xf3df117b24c20202,0x3dfa03df11cf3dfb,0xf904df1130c3eb51,0xfee2df110cebb04d,0xf10c0ceb0cebfe2d,0xc1a52df10c1614d,0xeb61f10ceba14df1,0xeb21f10ceb80f10c,0xceb0c10ceb0c10c,0x30f633df533df4e1,0x31c31c934df634df,0xe0f80f4c3df0c3df,0xace0f80f0dbb0dbb,0xc3bacdb0cdb0c3b,0xcebf34df0ce34df,0x533df0e1654df4e1,0xdf1c1c144df633df,0xcac80fbbbb80fd83,0xb1e1054dfebac0c0,0xb6c1c6ceb4c1c0ce,0xceb5bb5eb4cbb0ce,0xceb0cac0ceb3cac0,0xf11c1454df354df3,0x121fbb21f1bb9b2d,0xbb554df80f1ac1ac,0xc0c1cac1c632dfbb,0xc3eb11bb0cbbac1,0xf113eb3db03df113,0x110c0c70c711a04d,0xeb121011b52df10c,0xe04e1a0c10ceb121,0xa221ecc1e21e0220,0x102e1aadb0cdb0ca,0xfeb0a0a02023e00e,0x6c04c00c01e1054d,0xc052504c20c06c0,0x1223c00ca0c03ca,0xf21ac1a10ecc1221,0x2020732df20954d,0x5df3354df11a2cc2,0xdfc03df11335df42,0x3d3df1121130b613,0xc11d25df4c0c4c11,0x1214df10c2062df4,0xe3df1752df1d54df,0x1b54df1215121610,0x6c0b8b26c20e1e2f,0x8b24c2336c0b5d5d,0x24c230b5d36c62e2,0x4df9b0b221e5228b,0xbe2f8bf0b7d4dfc5,0x84df4c764df26c29,0xc2ca2df4cba2df26,0xe72df1a72df11214,0x20b1df2e2f2554e2,0x21e54c20e16c6c0b,0xc4c2674df4c3c24c,0x4c2116c0b6c113c4,0x1e2f0b214c54c125,0xe2f19e1df0b164df,0xc26c55a54df4c6c2,0xdf9f3df525262626,0x3df203df525df454,0x4df304dfcc3dfd0,0x4c24d3dfae2df225,0xf24c4c226c6c221e,0x2dfe2f39ff54dfe2,0x5d6c6c29de72dfa7,0x6c36c6c24c236c5d,0xfe2f224c4c224c23,0xdf22e2f671df064d,0x2f5e24c24c24cd74,0xc226c4c221b1df2e,0x4c6c24c24c224c24,0x26c26c26c22e54df,0xe130c1e14c24c26c,0xc5e152e10cee10c6,0x1b3df11b33df1e10,0x31c31c1b1b2b3df1,0xcdb0c3b2b5e51b1b,0x1b33df3e13b2bdb0,0xdf2e1f34df1e34df,0xb1c1c1bc73df1b73,0xf1e12b0c0c2b1e51,0xc2e10c1155e1d54d,0xe150e150e16c0e14,0x664df5110c0e13c0,0xe11e52b1b1c1b1e5,0x1cfe1435df625df1,0x228b3df14b3df110,0xf964dfaa5e5221e0,0xe1aa681df48fbf4d,0x1833df1143df102,0xb0dd0df0dd0df01b,0x4df02ba500e50551,0x121e12b06b1dfa98,0x1a0e150e150e100e,0xc0e14c0e1de1df0e,0xe13c0e150e150e16,0x550864df5113cf0,0xdf2caf3df1e50202,0xdf535df725df3554,0xf713dfe03df2c303,0xf604df404df3dc3d,0xdfbe2df9e2df954d,0x2df664df314df5d3,0x4c1ee1f4c1e3df85,0x51dfa64dfc1f1e6c,0x9df72dfb72dfc1ff,0xb4c91fc33df733df,0x6c8b6c8b4c1ee1f8,0xb1c3df6c36c5d36c,0x5dfb64df9bc1f8b8,0x4df9bc1f47f3bf00,0x72df784dff74df86,0xc33df733dff72dfb,0x3df2e6c4c1ee1f4c,0xf2b1dfc64dfc1fe8,0x4df6c4c1ee1f4cc1,0xc1f2e6ce54df6ca5,0xf6cc1fae1dfd64df,0x1f4ce1fe1f4c6c41,0x5df30c111e6ce1fe,0x30c3df03df11cb82,0x6c16c2e10c110c11,0xdf0e13c13c10c151,0x6c8b6cedd33df833,0xc1e58b4c8b6c36c3,0xdf19b2e3c9b3c8b4,0xd33df833df0e1084,0x6c1e3c4c554c1e6c,0x1f541f156c16c16c,0x6c556c6c13c13c14,0xc3eb1153c52e3c6c,0xceb113eb3d8c1130,0xb1eb2e1eb8c8c110,0xc2b113c11eb1eb1e,0xdf0eab0e13c3c2b3,0xc3df31c31c31f734,0xb0dbb2cda0df31f2,0x9b3c2b2cda0df0db,0x2babf94bf3c93c3b,0x330cebdc2b8c2b9b,0xb1dc2b8c2b330ceb,0xcab244dfabab0e1a,0x2babbbabda0dfab1,0xc2b2b3b1dfabab3c,0xc2b0ceb0ceb8c2b8,0x1f54dfb54df8c2b8,0x601df1bbbb2df11c,0xf2b13c2b1601dfbb,0xf110c2b118c2b10a,0x2dfbbbba64dfda0d,0x8c2b2b3c1c2b1c83,0xbb2b6c2b0ceb6ceb,0xb0ceb5eb8c2b2b3c,0x5dfdb0c8c8c0e152,0x13df8c8c635df92,0xc0c8c8cdb0c813df,0xc8c0c8c0c8c0c8c8,0xe3c0c8c0c8c0c8c0,0xf0c0c18c0c0c18c1,0xdf992df082dfc72d,0x4dfc53dfe33df933,0xf8d0f8d0fa34df83,0x2ffb63f5c3df3c3d,0x958f2e3cfb63f1eb,0xdf964df9b2e3c89f,0x2dfc72df884df184,0x44dfe33df933df08,0xf63ff83dfd0fd0f3,0xb1df1e3c63fb2fb2,0x4df3c3c175f2e3c4,0x2dfd0fd0f064dfc5,0xf1eb2f63fcb2dfab,0x7f11e3c1cf1e3c63,0xfb64df63f13ce4ff,0xe3cd0f932dfb2fd0,0x19f6cd0f4ce64df1,0x4c63f1e3c6cd0f4c,0xc3c5b2f4c63f5b2f,0xba25df3b0c7758f3,0xc73b0cdc113df77c,0x20020c70c778c008,0x24df17a7ab727cc2,0xdf0c7100c0424df5,0x2dfd72df6e3df7e3,0x1e21e0220e090f18,0xaa93c93caa221ecc,0x90f90f8c3df9c3df,0x82dfd72df984df00,0xdfa3c3ca02023e01,0x200223c3c03c05b1,0xc3ca3c3ca21ecc0e,0xdf21fc2dfe4f0103,0x4c002020bcf20c64,0xc2a2cc26c04c06c0,0x5b1df3ca524c0504,0xf18fe1cbb25df1e1,0x66f866f1b1b1f33d,0xc93c9b2b5e51b1b8,0x1ed1ac3df19b2b93,0xb66f66f1bf33df3e,0x13c12b3c3c2b1e51,0x5e1164df1aa3df2e,0x5d64df54e13c0e15,0x2e14c12b1b3c1b1e,0x113c152e1511e56c,0x313df1c25df654df,0x12102e17101ec3df,0x5b3df0e1a1ab1215,0x2ab3df9b3df6b3df,0x5bf184dfa2552200,0x21e0143dfd33df0a,0x54c1014c00a0a050,0xdf21a1a141f541f1,0x202020b32df50f74,0xf08fe1e25df11525,0xb3df17b3df11143d,0x51bdd0dfdd0df1bb,0xe12b69f884df2b1e,0xdf1b1e5784df509f,0x1132111e52b1bdd0,0x6d3df112113fc3df,0x84df12151218b2e1,0xe13c6c0e14f0df1c,0xb28b232328b2ed21,0xf29b4f0df8b21e58,0xb2291df191df705d,0x28b0e28b221e16c9,0x27b1df24f0df21e5,0xf14f0df151518b12,0x8b228b558b21ee1d,0x31b1df3df52528b2,0xdf704df30d3df11b,0x4df7d3dfce2dfd84,0xf5e8b2e3df1b1b41,0xd0dfeaff84df1d0d,0xb11b36c5d1b3c6c1,0xb58b52e8b38b13e8,0x5df1b9b1d0df8b8,0xc9b1b491df391df8,0xf243df1b194df1b6,0x4df1d0df5e8b343d,0x9e8b1d0df8b1df09,0x8b1bfe1df1b1d0df,0xf3711ae8be84df0e,0xf711373d3d11f25d,0x14142e173d11f25d,0xe1dc3d13d3d12c15,0xb4ed71e13cd34df0,0x71e58b2c8b734378,0xdf9b70edc79bdc8b,0x7552c747471e1d34,0x15141394df7dc7dc,0x5494df2c1dc1dc15,0x52c4dc4dc4c32df5,0x2df11cbcb331152c,0xf2df11cb3311330f,0x313132e1331f2df0,0x4df0e1cb313cb131,0xdfed443df1e13ce3,0xf8bfa3df1e38b594,0x9b3b8bd2f1e58bd2,0x4dfe34df9b3b1ecb,0xf543df443df1e1f3,0x93df1e3994df894d,0xf1e5d2fd2f193df0,0xb3b1ecb3b3bd2fd2,0x13b1515131a94df3,0x2df53b94dfd2f1cb,0x15cb53b33b33b3d3,0x3132e131f2df1cb3,0x34dfcb313cb13131,0xf33694df543df11f,0xcb3bd2f55d2f0b3d,0x1515131c94df3bcb,0x53d94dfd2f1cb13b,0xb53b33b33b3e32df,0x33e0303010e0105c,0xe0345e31e0341e30,0x23e01010204e0df3,0x2ee020e020e020e0,0x8e01b0e04a4df6e0,0x3b0e09b0e020e02,0xe27e0a3b3ba1e23e,0x2df3e311b12e3131,0x3b331bee31b0e32f,0x31b415b141b5b4e3,0xf303113311038b32,0x5b541b5b31b3283d,0x41b5b3b41b5b1b45,0xf3894df341b41b3b,0xd73df300e303994d,0xb5b41b45b5b1b3e3,0x1b1b5b2e34343b43,0x300e31e1b3b1b5b,0xe39b0e31b0e320e3,0x101b5b1b5b9e33b0,0x4047471e02010e0,0x1e047471e21e032e,0x21e055f2e010102,0x1b1e020e020e050e,0xa1e22e01b6e02ce0,0xe020e026e0a1b1b,0x3131e29e07b0e09b,0xbce37b3e33d7b12e,0xf415b1431f5b7e39,0xb0d42c5b3ab3673d,0xb498989b5b2c40d5,0xfdc304e3038b3239,0xab3e34282df4244d,0x83b9b5b431f45b5b,0x3034b0df349b1df8,0x5b31f31f5b1e300e,0xdf39b1f1df883b9b,0xe30ae31b2e34b0,0x343dd2e3239b885b,0x1e047471e022e020,0x624df04047871e2,0xe021e08e3df032e,0xe020e020e023e02,0x9b3e029e09b2e02,0x5a4df0a88a1e28e,0xe0201e200fe01b2e,0x11b3b1b11b07b022,0xe1b3b7b3b05f1b1b,0x41b9b889b2e1b882,0xb10e1b0e831b4838,0x9b1b1b51b55e1b11,0xb1b21b9b9b98989b,0xdf1b01b112811088,0x1b0e897f81e1bea3,0x82a4df1b9b889b5e,0xb2e1b881b01b1b80,0x1b1b2e9b1b89b1b9,0xb08280823e81b1b8,0xb1b281b821b9b889,0x39b123219b1bbd81,0xb228b8b22e3b223b,0xb9b8b8b21e9b28b8,0x28b2273df219b129,0x9b28b20e8b23239b,0xb29b9b0e8b252dd5,0x2df2444df9b239b9,0x28b8b229b28b2238,0x28b8b220e9b29b1e,0xb228b21e9b28b8b2,0x2b8b28b28b28b228,0x2bac2b32b12b32b1,0xac2bac2bac2e2bac,0xb2bea4df2b2bac2b,0x9b2b3c79f7bf90f2,0x1f8b2bcb2b12b12b,0x8b2b8b5a3df32b37,0x2b8b34f52b5d90df,0xdf9b2b12b90f2b9b,0x43df2b2b644df544,0x1f71f1a4df843df7,0x90df34f34f293df7,0xf2b34f34fd90dfd,0xb71f2bca4df2b1e9,0xf2e2bd90df2b34f2,0xfd90df71fda4df34,0xb90f90f2b71ff32d,0x30c112b90f90f2b2,0x3d4f2df11cb135df,0xc2e10c110c1130c,0xe13c13c10c1510c1,0xfed943df1e13c3c0,0xdf3f2f3f2f8b0a4d,0xe5f1e58be5f8b4a3,0xe13c9b2e3c9b3c8b,0x2ff2f2a4df943df1,0x3ce5f55e5f393dff,0x15151f2f11b4df3e,0x552b4dfe5f13c13c,0x53c52e3cf2f042df,0xb1dfe1cb235df1e1,0xb2b5e51b1b1e81b1,0xd1ba3df19b2b1e99,0x92b1e51b881b3e1e,0xc7e1ba3df6e12b1e,0x9981e53b4df54e13,0x1e5f2f2e14b4df18,0x17700713c152e151,0x20022b72b7371030,0x8fed0a72b727cc2,0xdf02b0284df744df,0xf020811df21e0463,0x2b0b3fab3f0a811d,0x308b09b012b10cb,0xba8b052508b28b03,0xb220029b0b3fa109,0x5b4df2a2b2ba2cc2,0x2cc202020142df20,0x3b7371030177007a,0x79b7278b220023b7,0x82df0844df8b8b0a,0xa02028b0e08b004,0xb10b84df9b09ba9b,0x28b030308b09b019,0xba309ba8b052508b,0xba28b8b220029b09,0x20208b208b2a9b9,0x13011711011a28b2,0x3d121512102e1371,0x2e01e1944df0e1a1,0x13c944df0a0a0502,0x28b030308b0ed01e,0xadc09ba8b00e508b,0xc1a151510129b0dc,0x242df508b4df21d,0x1171101152520202,0x21512102e1371130,0x4dfc44df0e1a1ab1,0x8b001582df0e1d4,0xdf0a0a00e5028b0e,0x55f0e13cd44dfc44,0x8b030308b0ed05d1,0x8b0dd5dd5500e8b2,0x6c1dfa905df09ba,0xf1df1a151510129b,0x52020208b508b216,0xe13c05fe13d9e152,0xf3a4dfd43df2e132,0x2c493dfc01dfc01d,0xe12bdcdc2b2c9c9c,0x50e18b0e130e18b1,0x4df0e1dc0e19b0e1,0xe1dc11611df5e1cb,0x42df9c9cdb4df2c1,0xcdc2c2bdcdc2b2c3,0x21e04e130ffe12b2,0x8b6e10a0a4b0204b,0xe150e18b0e130e1,0xfb4df2be1cb0e19b,0x2cb202020442df20,0x733103017330307a,0x373737323003373,0x2df0384dff44df33,0x8b0e08b0663df068,0xcbacb0a8b0208b2,0xb2df10bb4dfab4df,0x30308b0bd2df010,0xb09ba8b052508b21,0x8b8b220029b0cbac,0x208b208b2acbcba2,0x11311311a28b2020,0x133c52df11cbcb33,0x313131c52df1cb31,0xb3c054df31313131,0xc4df1054df1e13de,0xa4dff43dfe43df15,0xfbbbb7af593df334,0x4df0e33bcbcb3b7a,0xb8bbb8beb1e38b0c,0xecb9b3b8beb5bb5e,0x13c4df2c4df9b3b1,0xb801df1bbdb2df13,0xf10ecb13b1801dfb,0x3542dfbb34c4df7a,0x113bcbcb3b33b33b,0xdf11371130117110,0x212c1210113d1735,0x4df754df0e1a13d1,0x2021e0763df01158,0xb0301e1cbeb0a0a0,0x52508b28b030308,0x129b0dcadc09ba8b,0x4df21dc1a1cc1210,0xc202020642df209c,0x3113011311011a2c,0x1313131313102e13,0x30e030011854df0e,0x4df30a0a08b28b02,0x330303030301e11c,0x3b3309b33053308b,0x13b1a18b12101330,0x8b3303303308b33,0x3112e311211a28b2,0x2df1311333d2111e,0xb1331313131011d5,0x122002200220e133,0x233020202022e021,0x3004b2df21e3008b,0x30e13c4df2c4df1e,0x30303030302b2df1,0x3b3309b330533023,0xe23b8e20e10e030,0x3b212122110e011a,0x330bc4df23313b1,0x101103e11e203033,0x4e1a7e134e13d6e,0x5c4df1019e0103e1,0x6e03106e13d106e1,0x100a0e0a0e050e02,0x120e120e100e10de,0x31e27e011a0e1a0e,0x3e52df7e30c04df3,0x33b2e30033a6f2e,0x20782df0954df32c,0xdf0030e0a6f2a6f0,0x4c4df303b03b693,0xf3308b3303b2df33,0x9b33030303030a6,0xf32a6fa6f2303b33,0xa6f31e3b3300bc4d,0x3033b3b2a6f3b23]) KE Pa Pc rfl (by decide+kernel)
def M3:=[[E,A,J,C,Av,D,G,F],E::A::J::Ho,Go,E::HX,E::A::J::E9,E::A::J::C::FT,E::A::EC::EY,Gg,Fr,E::Hj,E::A::C::Kh,E::A::C::0xf0f0f0f0fff0fff0::Fh,E::A::C::B3::Fh,E::A::C::CT::Fh,E::A::C::CV::Fh,E::A::C::EH::Fh,E::A::C::H6,E::A::C::EI::Fh,E::Gw,E::A::C::Cr::Fb,E::A::Hl,E::A::C::Dw::Fh,E::A::F3,G9,[E,A,C,Aa,D,G,F,Z],E::A::C::Aa::Jc,E::Hs,E::Jd,E::GF,E::A::C::CY::Jc,E::A::C::CZ::FT,E::FU,E::Id,IB,E::A::Ic,HV,Kt,[E,A,C,D,G,F,Ah,Cb],E::FW,E::A::Js,E::Ii,E::GE,Gd,Fy,E3,Ha]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Qd:LevelN true KA 9 M3:=levelStep_fast (nl:=1030) (nx:=Pe) (decHints KN 3797 [0xe1300fe1334e1311,0xf4df1b1b5b35e132,0x4df11b5bda2df1b5,0xc94df1a94df2e1d5,0x1e51e3083df122e1,0xe167f11b11311e3b,0x1b5b3b1b1b5b5e50,0xb2e150e134e13b1b,0xe150e130e132e13,0x533113b0e19b0e15,0xf25e11e56e30d4df,0x2200220cfe1a35d,0x205051e0123e1210,0xe50e19d121101020,0xe1a0e2cf4df0e25,0xe126e150e101e19d,0x19b0e150e150e130,0xd4df52511b02df0e,0x4df1e50202505501,0xd3dfde2dfbc4df80,0xf0d4df514df3e8b8,0xdf3e8b3e3df952d,0xb6c0dffaf2d4df6c,0x54df0e8b7f4df8b8,0x882df1d4dfe54dfa,0xdf1e8b053df982df,0xdfab1df3d4df6c0,0xc0dfde8b5d8b8b6c,0x6c0df7f1df4d4df6,0xe3113b1f13313e8b,0x3132e1333d31f111,0xf5b2e3119b113131,0xbea2df31fab31f31,0xf11f54dfb54dfab5,0xbb5b1e3153dfb82d,0xbbb1df883b9b5bbb,0xb0e10e322e3b1f39,0xb2c5b0d5b0d5b2c5,0x8b3239b9b98989b5,0x110e311dc331f6e3,0x813b9b5b1bb15b5b,0x113311b1f318f1df,0x85bee32d4df31f33,0x20020e152e3239b8,0xb422dc272cb23b1e,0x29b8842e20023b43,0xdf2321030724df21,0x22022002200229e3,0x20229b2202022e0,0xe2a0e29be20e022,0x28b020a05df0208b,0xe20e0f5f05d2df0e,0xdf2ec4df29b889b5,0x20d2df2122010fc4,0x202202203d4df0e,0x220503e230203020,0xfe1cb1b5e1200f25,0x2df1b8f4df0e1b0c,0xb1e1164df11b1bfa,0xf19b889b1e51b881,0x5e51e18122e11b4d,0x19b19b9b98989b9b,0x19b3e150e181e19b,0xe82e54d4df51b54e,0x52e1511e532e1211,0x9b39b19b1e3b1bd1,0x3b3b1b3b1b3b39b1,0xf9b9f4df4e9b5e8b,0xb1b264df9b9b5a2d,0x13e8b1e9b5e8b7b1,0xb58bdd59b2e8b38b,0xb7e8b19b32e9b1e8,0xb1aabaaabbe8b3e9,0xb42f42fab3a1ab3a,0x42f7b7bab42f42fa,0xd4dfaba42fabadab,0xdacba1a9baedaabe,0x82dfa464df364dfe,0xaada7ba7bad82dfc,0x8ba3c37f9bf2eaad,0xdfad8ba8b7b3a37b,0xb9c2dfad5add5fd4,0xdf1aedaeda9ba8b8,0xd0dfeb2df7b7bdc4,0xa1eeda7d0dfadad7,0xdfad7bdd4df7d0df,0xadadaa7b7ba7b742,0xc30c18c0c8c0c8ca,0xc0c8c0c0c8c30c18,0xc8c0c8c0c8c0c8c0,0xb3c1e82dfcb4e3c0,0x2df7e4df2e4df3c9,0xa4df353df253dfe8,0xf24f793dfd4fd4f5,0xf44f1e3c24ffcffc,0xf3d4f8bcc4dfed54,0xf8b24f8b7c2df3d4,0x9b3c8b24f5fcf5fc,0xffc4dfec4df12e3c,0xf0c2dffb2dfd4fd4,0x4f3e3c24f1efcf24,0x42dffcfd4f3e4df2,0xdb0e70075e3c24f8,0xdb7dbdb73bdb773b,0x7a79727db22002db,0xc0824df924df8c,0xcae3dfbe3df0c78c,0xc0090ff82df003c3,0xa02023e0f82df003,0x3c03c0cb1df93c3c,0xecc1e21e0220e03c,0xf2d2dfaa1e9aa221,0xc0e20022190f1d2d,0x6e4df0a1e9a21ec,0x2df54f044f08e4df,0xf204e4df21d2df2d,0x5e4df002020942d,0x2a292d4f0daf0d4f,0x9fcf224f0fcf024f,0x74df0dfe1cb1df3c,0x7ba1bed2e1cb2e1a,0xb11b3fce11ea1e5a,0xe150e150e130e18,0xbe4df511b3f0e19b,0x1fe11e5a1b7ba1e5,0x8b173df2e1a84df1,0xe18b1e11e9b1e51e,0x150e130e18b119b9,0x5119b0e19b0e150e,0x2fe11e51e8b1e58b,0x1cb3e13c11263df1,0x1bb01dfb01df1bcb,0xdf1e12bdcdc2b1e5,0x8b2e1dc1155e1ad4,0xb0e150e150e130e1,0xe5ee4df511dc0e19,0xffe11e52b1bdc1b1,0x8b5d2e13c1363df0,0xb1df0f4df2b1e51e,0xb3e155e18b1e12bd,0xe150e150e130e18,0x58b511602df0e19b,0xfe1cb111e51e8b1e,0x13d2e1b74df1cb0c,0xcb73b1e57334ed2e,0xe150e130e18bde17,0xf511cb0e19b0e150,0xe531b31b35532f4d,0x294dfde18b02fe11,0xb1e54334773df2e1,0x18bae18b1e14cb43,0x9b0e150e150e130e,0x8b35538b511cb0e1,0xe1835df111e538b3,0xcb4e1c74df1dc0cf,0x901df1b1ed2e1cb1,0xdcdc2b1e51b901df,0x30e18b2e1dc9e12b,0xe19b0e150e150e1,0xc1b1e54f4df511dc,0xe1302fe11e52b1bd,0xe3973df2e1794dfd,0xb6e131e11e3b1e51,0xe150e130e132e13,0x7e3113b0e19b0e15,0xdf0e33f2df1e31e5,0x3b5e3cc0df8e3714,0x3453df55664df1e3,0xdf2e3d94df3b94df,0xcc0df1b183df3e73,0xb893df2e31bcc0df,0xdf351b51b32c31e3,0x3b53b53b3b1e30d4,0x8b2e3cc0df0e38b3,0x33b0e39b0e35d2e3,0xb1bcc0df3b1b350e,0x2e1013fe11e33b3,0xe1a1f8e1be01015e,0xe050e0500e1310c,0x152e102e10020e02,0x117b0e17b0e150e,0x71e56e06f4df50,0x174e3df75f4df77,0xb7278b2200237103,0x4dfd74df764dfa7a,0xdf0e92df392df068,0x8b0e08b08b8b0863,0x53f5d53f0a0a0202,0x92df1392df30105d,0xf4dfa28b8b22002e,0x1030308b0a9f1df8,0xdf09ba8b052508b2,0xf8b8b29b02cfaa05,0x202028b08b207f4d,0xe1e74df0bfe1a28b,0xb05051e0ed2e15d2,0x18bae18b1e107b02,0x9b0e150e150e130e,0x5508b511802df0e1,0x5440041e508b08b0,0x4b2342c0302c44b5,0x4df42002287f487f,0xff74df864df7b4af,0x963df0f92df5784d,0xf0e0202963df91f0,0x507b07b993df0053,0x4df251b52f92df9d,0xaf1df57b553f001d,0x8b087f287f08b25,0x353f0308b8b6f4df,0xb105df09b7b8b05d,0x87f20e59b0c02df7,0xfe1020287f7b287f,0x1e01ed3e1084df0b,0xe18bde10a0a0505,0xe19b0e150e150e13,0x2055053f511b3f0,0x11a0bfe1a111e502,0x4b74741ab3e1ab1a,0x2b2b7aba72ba7ab7,0x31f08fe107eb2b07,0xe10d0e12c0e130e1,0xe1d02df91e13b9b1,0xf4b1e1333e1dc2b1,0xb42b4a4bbbb4af4d,0xba2b2ba0422b0422,0xe00e152b22b52b22,0x1e21e072e0701e71,0xdf07010e010101e7,0xe0aee0984df00ce3,0xdf01ea1e22e090f5,0x10e0107e4df02e4,0xcba1e020e026e01,0x1010cb2e04cf91e,0x1e200fe01010ed0e,0x351f1e30a052e020,0x4df4e39b4e351f6e,0x53df592dfaf4dfa6,0xdf2e32cb8fb8f2c5,0x9bfb1df883b9ba93,0xfb8f2c51f2e351f3,0xb9b1e32d4df32cb8,0xe351f39bbf1df883,0x8b8f89b3b8f351f2,0xae351f2e38b33b9b,0x3b23b43b4400433b,0xb8842002233f433f,0x30a24dfb24df2c49,0xfde3dfee3df342c0,0x33f020692df0c64d,0x93df00f5f0e033f2,0x9b0c9f89b96f9bb,0x4df2233f33f29b9b,0xdf9b889b2f5f003d,0xf0105df03e4df4e4,0x33f23d2df4d2df45,0xb233f9b233f82f5f,0x20233f28b033f08,0x9fb4f8308b0308b0,0xb3b554b3b4b3b4bc,0xb2b0df4b2b0df3b1,0xc4b9b889b1b881b1,0x55d64df33b2c5352,0xb0df2b0df1b653df,0x93df1b897f81b1b2,0xb4df3b4df9b889bc,0xda3dfe6f5105df52,0x4df1b51b51bca3df,0x89b96f9b597f854d,0xe59b9b59b5cf1df,0x1b96f9b82b0df89b,0xdf1b8b52b0df58b,0x358bdf4df8b2e82b,0xdf94f85d97f388b5,0x22e02047471e0cf1,0x4df04087972e22e0,0x6fe0fe3df042e0c2,0x1e21e022e025e080,0x1b2e05e4df08998,0x20e020e020e021e,0xf5f1e026e020032e,0x22e0201e2008b0e0,0x1b2e81b818fe1080,0x4b4df189981e51e8,0x5e57e1802fe122e1,0xdf5853181881e988,0x586e181e982e5df4,0xb1db118152e1511e,0xf91db151db182e1d,0x14df1190f2b1b05d,0xb5e3df32b11393db,0x4dfa53df11f64dfc,0xbfb55fbd93df886a,0x90f2b2bd9f9990f2,0x15d4df9b2b3c9cb9,0xb2b119112b151518,0x5ef4dffb11cb9119,0x398b889988a42df5,0x558b2b5952b388b9,0x2e13b13b1e1558b9,0xc05df918b1518b18,0x3b1139115e0df9b1,0x88bb53df11074df3,0xb9b999b8b558b8b8,0x1df9905df9ba4df2,0x151818b7a3df2b29,0x9119b9b119119b15,0x8b888b558b8b11cb,0xb388b9398b888b99,0x58b9558b8b559558,0xabdbabdbaaab0e15,0xdbabdbfbdb88abdb,0x9391aeda9d05df9a,0xba792dfa174df3a1,0x5df9aaadafba887,0xedacb9199baeda9e,0xadfb1c2df886d4df,0xaadf1df99edafbad,0xff4dffb1a3c919ed,0x621df988b42df4d8,0xda388b9398b8ed89,0xb9598baa721df99e,0xb3baaabf6fed95a8,0xa2e8b888b3bab3ba,0x9391a4afa9f05df9,0xba892dfa274df3a1,0x15df9aa8ba8ba888,0xdacb9399ba4afa90,0x115df9a2e8b888b5,0xdf919cd4dfa4afa9,0x888b8b88b8b1a491,0x88b9398b888b998b,0xb9598ba8ba98b9a3,0xdb8cdb8c8b8b95a8,0xfbdb885cdb8cdb8c,0x91dbdb99dbdb8cdb,0x2dfbf4df3c3db193,0xdf887a4dfc53df99,0xc3cfbb2fb2ffbe93,0xc19cb90e3cebf993,0xb2c2df887d4df9b3,0xf993c3cfbb2fb2ff,0x13ced9190e3cef1d,0x8c42df4d8005dffb,0xfb388b9398b88998,0x5fb8b9598bfbfb99,0x3b43b4400489f3c9,0x49b9948b48b44004,0x2df0574df3410301,0xb08b8b00f5f0e0a9,0xc5f903c0df9b08,0x8b008b9b030cb05d,0x4df1e4df9b999b2e,0x8b1ac2dfcaf0100e,0x8b908b808b8b08b,0x98b98b308b0308b0,0xb8b958b8b0501e8b,0x1e71e21e01e71e08,0xf3df07010e01010,0x9be0cb072e0dc070,0xf01e91e21e0ed7e0,0x1010e08e4df06e4d,0xe0201e209fe090f0,0xcf09009022e02052,0x3bb1f3bb1fed0e04,0x8b888b3bb1f3bb1f,0xb19391db9b999b2e,0x92dfcf4df674df33,0x9b2e8b888bd53dfb,0xb4df9b4c1df993af,0x85f9a05df9fa4df0,0x8b888b8a3df9a3df,0x9bff1df993af9b2e,0x8b8b19b39195d97f,0xb888b998b888b8b8,0xe8b98b98b3819398,0xe18b8b958b8b9591,0x1e01e1cb4e13d05f,0xf5de1ed1090a0505,0x18b102020550105d,0xb3f152e1511e532e,0xe1cb3d1935dfcb11,0xcb3d12c151cb1cb2,0x53df11774dfdccb1,0x1f0df1f0df8a4dfe,0xf1edc2c552cf93df,0xb151511f0df18d4d,0xdf55205df2c1dc1c,0x152c52c1edc2cd42,0x2c1cb1cb2e1cb1cb,0x11874dfcb1cb12c1,0xf2f0df9a4df063df,0x7e0df2c0a3df2f0d,0xfdcdccbcb2c7e0df,0xdf12c12f0df19d4d,0x5df2c1dc1dc17e0,0xe42df7e0df7e0df3,0xcbdc2cdc2c1edc2c,0xb3cb2e3cb3cb3cb3,0x5df415df33b33b3c,0x15dfb63df0a2df91,0x6f76f86f1a3df335,0x15df3bcbcb3b86f7,0x6f76f86f3c2df338,0xf86f3bcbcb3b86f7,0x3b3f42df76f3a15d,0xa2df3bcbcb3b33b3,0xa03df3a2df2a2df1,0x63df3d513dff03df,0xc15dff63dfe63dfd,0x3df361f361fd15df,0x21f80f80f7c3df6c,0x25df3b0c80f80f1e,0xc091dfa9f635df9,0xc0cf15dfe15df3b,0xf625dffe2dfee2df,0xdf1a2dfe25dfc25d,0x5dfe63dfd63df2a2,0x80f2a3df61f61f02,0xa25df0c80f21f21f,0xdf0c125df0c5c1df,0xc61f0c225df0ca52,0x5df2e0c21f0c80f0,0x2df61f61f525df42,0xf1e21f80f5c2df4c,0xc502dfb25df0c80,0xdf21f61f725df80f,0x12df61f0c61f052,0xcbcb0c80f21f0c0c,0x435df825dfcbcb33,0x3035dff63df3a2df,0xf21f21f80f3a3df3,0x3cb3cb3bcbcb3b80,0xdf33b33b3cb3cb2e,0x21f80f6c2df33335,0xf3bcbcb3b80f21f,0x3152df21f3535df8,0xdf3bcbcb3b33b33b,0x3df4a2dfa35dfd25,0x2e8b338bcb33cb07,0x8bcb33cb3bcbcb3b,0xe33bcbcb3b2e8b33,0xb8b33b33b38b38b1,0xe8b38b38b38b8b38,1]) KE Pa Pc rfl (by decide+kernel)
def MD:L LN:=(M2++M3)
theorem Si:LevelN true KA 9 MD:=(LevelN_append Qc Qd)
def Sy:=toC16 MD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Sl:302=MD.length:=by decide+kernel
def L2:=[AT::E2,Q::E2,W::E2,BR::E2,Iz,AA::E2,HB,Kl,Ad::E2,Gu,HI,H7,IY,Ba::E2,Ku,Kv,Ar::E2,E4,FI,Kz,Gp,E::A::HY,G9,Fx,IC,HZ,Kw]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Qh:LevelN true KA 10 L2:=levelStep_fast (nl:=302) (nx:=Sy) (decHints KN 2549 [0xb3d1cb3b3d1cbcb1,0x3d1cbcb3b13d1cb3,0xd1cb3b8b1cbcb3b1,0xb3d1cb3b8b18b3b3,0xd1cb3b1cbcb3b8b3,0xb13b13b13b2e13b3,0xdfcbcb3bcb3bcb13,0xb3b041df95f11f31,0xbe0dfbe0df2c26f3,0x3b1aaf3bcbcb3b2c,0x1cb13b1be0df12c1,0xbe7fbe0df3bbaf2c,0xecb3ddc3b2ccb3e3,0x7f341df0ecb3ddc1,0xf75f35ff32df08ff,0xdb4f8bf8fc32df07,0x8bc3f8bcaf5db4f5,0x3fdd590dfdd590df,0xcbdc70f17f70f8bc,0xcbdccbdccbdccbdc,0x8f0ecbdccbdccbdc,0x251df36f70fcbcb2,0xfb4fb4ff6f54ff4f,0xf590df590dfc3f45,0xfcb17f70fcbcbc3,0xf44fb4fb4f09fcb7,0xbc3f590df590dfc3,0xf18fc3fcb70f70fc,0xfcbb4f74f590dfb4,0xb70f70fcbcb70f70,0xdfcb861dfcb3ddcc,0xdf3d29fdccbcbf52,0xdffaff7f441df502,0xdfeafe6f731df822,0xd94f8bdaf0ecb522,0x14f8b561df5d94f5,0xdd690dfdd690df8b,0xdc70f84f70f8b14f,0xdccbdccbdccbdccb,0xecbdccbdccbdccb,0xf39f70fcbcb661df,0xff51dfa5f38f361d,0xdf14fc51df94f94,0xf70fcb14f690df69,0x27f94f94f0bfcb70,0x14f690df690df14f,0xb70fcb84f70fcbcb,0x90df94f461df14fc,0xb70f70fcb94f19f6,0xb0e8bcb70f70fcbc,0x922df0e8b3d0e8bc,0x2df0e8b422df0e8b,0xdae8bb32df0e8b04,0xbdc3bdc3bdc3bdc5,0xb3b9b2e8b5d1e8b3,0x6fb61df56fe3f9b3,0x70f9b4e8b5d8b8b4,0xf70f9b5e8b9b70f,0xc0f4e8bcb9e8b9b7,0xbc0f8bc0f8bc0f8b,0x5ddcf8bc0f8bc0f8,0xf571dfc0f8bc0f8b,0x3bf671df59f2bf48,0x8b5d5d8b471dfb5f,0x71df5afe7f58f5af,0x5d8b271df1bf4bf7,0x5af74f5bf5af8b5d,0x9f69f5af8b5d5d8b,0xd3d15d8b5d8b5af1,0x3d3d1a22df3d3d13,0xd3d8b1cbcb1b12df,0xd1dd58b18b3d3d15,0x2dfdc3d3dcb18b53,0xb170fcb3dcb3d1d5,0xb13d1cb3d1581dfc,0x3d167fcb179fcb1c,0xb1cb3d12c51551cb,0x8bf6bf11181dfdcc,0xb2c552c7bf67f67f,0x5167f19bfcbdcdcc,0x5537f2c1dc1cb151,0x52ccbdcdccb2cb5f,0xf3d1cb1cb13d152c,0xdfbbf1212dfa9f68,0x1df5d15d9d8b1c42,0x8b5dd1dd58b18b49,0x5f1452df791dfcb1,0x1df1191df1cb90f7,0x5f15199f19d2e1c8,0x9f68f90f1891df12,0xa81df89fabfbbf1a,0x5fb81df9d9d091df,0x4f991df90f25f552,0xd1391df291df90ff,0xdf56f0df1547f19,0xdf25f138f190f16f,0xf9d90f9d1bf55591,0xb1525f590f9db61d,0xf8b8b13d18b1cb18,0xb1912df8b8b1b22d,0x8b18b58b10e8b5d8,0x8b1552df8b8b18b5,0xe91df11a1df1cb8b,0xdf18b1518b18b2e1,0xdff91df5e0df12a1,0x52e8bb9f47f110a1,0x44f3a1df5e0df8b5,0x5d8b8b18b8b5e0df,0x15e0df8b1518b58b,0xb54e8b558b8b127f,0xf13d10ecb3d3d158,0x8b1c22df13d1142d,0x2c8b18b3d3d15d3d,0x3d3dcb18b2c3d1dd,0xcb3dcb3d1e52dfdc,0x1ba1df1ecb3d170f,0xcb1cb113d11b1df1,0xcb3d1dccb12c12c1,0xfdbf11da1dfca1df,0xdf4e0dfea1df9a1d,0xc0df2c2caa1df4e0,0xdcdccb2c2cbc0dfb,0x2c14e0df1fa1dfcb,0xf2c1dc1cb1bc0df1,0xbfbc0dfbc0df0b1d,0xcdc2ccbdcdccb2c2,0xbfb1df3d7a1dfcb2,0xf3dcb1dfcb6a1dfc,0xd9fc9fc42dffbfe9,0xd55f8b5b1df212df,0x8b91f8bc5f5d55f5,0xf1fdcfddfc1dff1f,0xdf3f8b4c1df91fdd,0xd6f652dfbc1dfcbe,0xb1dfab1dfcbede6f,0xdf9a1dfdbf5c1dfb,0x6bf7c1dfdb1df7b1,0x55f55feb1df8b1df,0x1ff1ff1f91f9b1df,0xc9fed95fcc1dfed9,0xf89fabffbfe9fd9f,0x1df55f55febfa81d,0xed91ff1ff1f91f6b,0x55f6c1dfed54ff9f,0xff1ff1f91fb9f55f,0x1feda5fec1dfed91,0x71dff1ff1f9c1df9,0xeded46f55fed91f2,0x8bcb0e8bed91ff1f,0xdf0e8b5d8b8b3d0e,0xbe8ba12df0e8b242,0x6d1dfcb0e8b752df,0x1df4d1dfaa1df0cf,0xb5d1df7bfad1df7d,0xaf26fdd1df4af5e8,0xdfb81dfbd1df57f4,0x4af4e8b5d2e8b6b1,0xf5e8b4af45fed1df,0xb4afc51dffd1df4a,0x8b5d4e8bcd1df0e8,0xdfcbcb33d1ecb34e,0x8b3802dfcbcb3342,0xddcb8b38b3cb35d3,0xb3cb3bcb38bcbcb3,0xa1df0ecb30ecb3bc,0xb3cb3cb2e3cb3cbb,0x8f4e1dfcb33b3cb3,0x5e1df7b1dfc81df7,0xf1c0df16f4d1df33,0xf3bcbcb3b16f1c0d,0xdf16fe91df336e1d,0xbcb3b16f1c0df1c0,0xf1c0df388f16f3bc,0xbcbcb3b33b33b359,0x3d22df1cb3cbcb13,0x8b33dcb1df1df1cb,0x3dd18b38b1cb35d1,0xb1cb3cb1cb38b1cb,0x9fcb1cb1cb13131c,0xaf3131313131317,0xd1df331cf8b1df11,0xaf5d0df5d0df9af5,0x31de1df3bcbcb3b9,0x13b3b15d0df19af1,0xdf3ee1df9af3b1cb,0xb33b33b3471df5d0,0xb8b3cb8b33bcbcb3,0xcf1df8b8b3e22df8,0xf8b8b3442df8b8b3,0xb30e8b38b8b3302d,0xb8b8b3cb8b8b30e8,0x8b33cb3cb3cb3cbc,0x3b38b38b8bcb38b3,0x9f1f1df0f1df33b3,0x3b2e8b338b9b1df9,0x3b2e8b338b3bcbcb,0x38b8b38b8b3bcbcb,0xb3d3d11e8b38b38b,0x13d1542df13d10ec,0xd3d15d3d8b14f1df,0xb2c3d1dd2c8b18b3,0xf1ecb3d1dc3dcb18,0xcb2e1cbcb3d1bf1d,0xb1cb3d12c12c1cb1,0xf117f1df6f1dfdcc,0xdf8f1dfbb1dfab1d,0xc2c6d1dfbd0dfbd0,0xb2c2c9c0df9c0df2,0xdf19f1dfcbdcdcc,0xc1cb19c0df12c1bd,0xdf9c0dfaf1df2c1d,0xdcdccb2c571df9c0,0x13d3d1cb2cdc2ccb,0xdf3d3d1032df3d3d,0x15d3d8b1cbcb1ae1,0x3d1dd2c8b18b3d3d,0xcb3d1dc3dcb18b2c,0x202dfcb1cb1cb1cb,0x12c1cb1cb1cb13d1,0xf11ef1dfcb1cb12c,0xdfce0dfff1dfdb1d,0xfac0df2c7d1dfce0,0xdfcbdcdccb2cac0d,0xdf12c1ce0df1002,0x102df2c1dc1cb1ac,0xc671dfac0dfac0df,0xb2cdc2ccbdcdccb2,0x1132df38b13d8b1c,0x42df18b19e1df38b,0x18b8b3fe1df18b16,0xc38b18b38b18b38b,0xb31e13131cb38b1d,0x13131318b38b18bc,0x38beb1df11402df3,0x18b3bdcdc3b2e8b3,0x8b1dc13b18b18b13,0xb5d38b8b38b8b30e,0xf3d5f1df1e8b38b8,0x162df062dfcbb02d,0xb1df3b1df3d2b1df,0x1df6f1dfcb3e1df4,0xa1dfca1dfc02df7f,0xdf5cfef1df4e1dfd,0xf6c6c402df0af181,0xe1f41f41fe1f0f1d,0x8f3cf31df312df3c,0xfd9fc9f691dfa9f6,0xc5d6c8b902dfac1d,0xf8be1f8b2e1df5d6,0x3c8be1fdd41fdd41,0xfe4f852df412dfcb,0xaf6cf012dfcb3cf7,0x3cfd9fc9fa9f68f1,0x41f41fe1f57f6c6c,0xf3c36f512df3ce1f,0xf91df6c6c4cfd02d,0xe1f1e41fe1f0a1df,0xfe1f3c39f612df3c,0x6c771df41f6c112d,0x1f41f3c3ce3f6c3c,0xb8b3d8bcb0e8b3ce,0xdfea1df8cf8f1df8,0x8bff12dfff1df5e1,0xf9cf3c0df5e8b1cf,0xb5d8b8b3c0df041d,0xd1df0e8ba42df0e8,0xcb0e8b952dfbe8b1,0x8bebf091df98f3cf,0x222df3c0df8e8b5d,0xc0df5e8b3c0dff6f,0x3c0dff51df322df3,0xbcbbf1dfcbcbbe8b,0xdfcbcb30ecb3cb3c,0xb33b3cb3cb2e3581,0x2dfcb3dcb3cb3bc,0x5c1df191df332dfc,0x4d0dfa6f0cf338cf,0x3bcbcb3ba6f4d0df,0x3cbfcbcb3f22dfcb,0xcb8b35d3cb38b3cb,0xcb3b8b3ddcbcb38b,0xf33acfcb3cb3bcb3,0xd0df4d0dfa6f1a1d,0xfa6f3bcbcb3ba6f4,0x3b348f4d0df3432d,0xf1df3bcbcb3b33b3,0x8b6e1dffa1dfacf9,0xb3d8b262df8bcb0e,0xf002df8b8b681df8,0x5e8bde1df9bf532d,0x8b3afaaf832df3af,0x8bb91df8b942df0e,0xf632df4cfd02df8b,0x8b6c1df391df291d,0x3af09f932df3af5e,0xbb52dfbe8b5d8b8b,0x3af8e8b5d8bcb0e8,0x2df0e8b3af0bfbcf,0x1b1df1cb31ae8b73,0x1cb1cb1202dfcb13,0x13021df1cb31cbcb,0x5cfcb313cb135153,0xcbc12dfcb7c1df11,0x2d1dfcbcb1cb17cf,0xdf33f12df3d1dfcb,0xbcc0df55cc0dfad1,0x32dfcb3d13bcbcb3,0x1cb13b3b15151315,0xb58b15d3cb18b33b,0xb1cb3b8b1dd5cb18,0x2dfcc0dfcb1cb3bc,0x3b33b33b33bf5374,0xe178f1332df15cb5,0x53f1cb13d1cb13d2,0x2df187f1511f1df1,0xaf6cf012dfb3f1d4,0xdfe9ffbfe9fbbf11,0xf53f53f98ffbfac1,0xfb3f87f5587fbd1d,0x1df1b3f251dfe42d,0x5153f1632dfbbf69,0x2df1361df1b3f151,0x58b15d53f5d18b84,0xcbb3f8b1dd5dd18b,0xb1a61df49fc52df1,0x3f4bf55b42df87fc,0xb3f53f56f53fb3f5,0xf432dfaf1df587f5,0x42df102df88f0b1d,0x1ef3f8bee1df37f7,0x2df96f8b5d5d8b8b,0x2df112df96fbaff4,0x3f8b9c1df591dfb4,0xdf8b0e5d8b8bf3ff,0x6f18f052df96fcd1,0x2df8b8bf3ff3f8b9,0x152df96f8b0e5d73,0xb5ddcf8b96f461df,0xbf3ff3f8bf3ff3f8,0xdccbcb3cb5d8b5d8,0xb3cb3cb2e3cb3cb3,0xbcb3cb3cb3bcbcb3,0x891dfd42df312dfc,0xfdd1df339cfcc1df,0xbb8f0c0df0c0dfb8,0xb3dccb3b28f0ecb3,0xf33832dfdccbcb3c,0xc0df0c0dfb8f2a1d,0xb661df0ecb3bb8f0,0xfdccbcb3cb3dccb3,0x58f0c0df3f42dfb8,0x8b3cb38b333b33b3,0x38bcb3bcbcb3b5d3,0xccbcb3bdccb8b3cb,0xccbdccbdccbdccbd,0xecbdccbdccbdccbd,0xbcb602df2cf3ddc2,0xdf3f1dfcbcb3ddcc,0x1dfe42df512df2f1,0xf5ff5f222dff9f99,0xdf0a0df33fed1df,0xf70fcb70fcb33f0a,0x5ff5f932df2ecb17,0xdf0a0df33f3a1dff,0xcb70f70fcb33f0a0,0xfa52dfd32dfe32df,0xa1dfe6fa31dfc52d,0x5f052df33f4a1df5,0xfcb33f5bf0a0dff,0xf5f8b252dfcb70f7,0xfcb5df5f8b85f5d,0xa0df8b33fcb70f7,0xfdd0a0df8b33fdd,0x2e1cb1cb117f70f7,0xcb1cb1cb151cb1cb,0x12dfcb13d1cb13d1,0x97f322dfec1df116,0xf552b0dffd1df97f,0xdfcb70f70fcb2b0d,0xf1c52df1622df722,0x1bcf0e1df1e1df75,0xfcb70fcb1515197f,0xdfcbcb1cb184f70,0xb97f69f55152df2b,0x8b352dfcb70f70fc,0xf5cb5d97f8b15d1,0xfdd58b1dd18b557,0x84f70f7]) KE Si Sl rfl (by decide+kernel)
def Q6:=toC16 L2
theorem Qj:27=L2.length:=rfl
def Qg:=[E2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Qi:LevelN true KA 11 Qg:=levelStep_fast (nl:=27) (nx:=Q6) (decHints KN 62 [0x41df95f74f341df,0xaafa31df44f441df,0xdcff3fbaf5d5de4f,0xf35f36f70ff3fdcf,0x8f26f85f54ff7f70,0xdcff3ff31df5d5df,0xf75ff6f70ff3fdcf,0xff3fe7f5d5df4f70,0xdf09f70ff3fdcfdc,0xcf5d45ff3f70f731,0x5dd6f5d70f5de6fd,0x70ff3fdcf70f]) KE Qh Qj rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACh:LowN true KB KA 12:=lowSearch KC Qi (by decide+kernel)
def T_raw : Nat := 4547858394547550408
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := KA) (V := 14) (p0 := 32) (p1 := 33) (p2 := 35) (p3 := 63) (by decide +kernel) (by decide +kernel) KC (by change LowN true KB KA 12; exact ACh) h hlt
end PEqualNP.Outside.V_meta_127837__k14

theorem PEqualNP.Outside.V_meta_127837__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4547858394547550408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4547858394547550408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127837__k14.upper, PEqualNP.Outside.V_meta_127837__k14.lower⟩
