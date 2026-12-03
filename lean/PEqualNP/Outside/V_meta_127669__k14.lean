import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127669__k14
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
def p0 (z:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x z then true else p0 z xs
theorem p0_eq (z:Nat) (l:LN):p0 z l=l.any (Nat.beq · z):=by induction l with | nil=>rfl | cons x xs ih=>unfold p0;cases h:Nat.beq x z<;>simp only [List.any_cons,h,bcf,bct,Bool.false_or,Bool.true_or,ih]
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
def canon (d x:Nat):Nat:=let dx:=Nat.xor d x;bif Nat.blt dx x then dx else x
def u1' (m:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x m then true else u1' m xs
theorem u1'_mem {m:Nat} {P:LN} (h:u1' m P=true):m ∈ P:=by induction P with | nil=>cases h | cons x xs ih=>unfold u1' at h;cases e:Nat.beq x m<;>rw [e] at h;exact .tail _ (ih h);exact (be e)▸.head _
def u1 (d:Nat) (P:LN) (m:Nat):B:=u1' (canon d m) P
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B):u0->B
 | (d,cL,cp,P)=>
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
   if u&& !(ca||u1 d P ma) then false else
   let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
   if v&& !(cb||u1 d P mb) then false else
   let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if cz||u1 d P mz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else (u||ca||u1 d P ma)&&(v||cb||u1 d P mb)&&Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,bo] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | h
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · have hm:=u1'_mem h;unfold canon at hm;dsimp only at hm;cases hb:Nat.blt (Nat.xor d (Nat.land w d)) (Nat.land w d)<;>simp only [hb,bcf,bct] at hm
    · exact hP' _ hm
    · have e:=hP' _ hm;rw [show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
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
     obtain ⟨⟨a',b'⟩,lt⟩:=h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=by cases u <;> first | (simpa only [bfo,u3] using a') | exact hka rfl
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=by cases v <;> first | (simpa only [bfo,u3] using b') | exact hkb rfl
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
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
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,(r7 u (r8 s.1 s.2.2.1) c.2).map (canon s.1))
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
 have b2':t0 f bk ((r7 true (r8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) q.2).map (canon (Z.getD q.1 (0,0,[],false)).1)):=fun v hv=>by
  obtain ⟨x,hx,rfl⟩:=mm.mp hv;unfold canon;dsimp only;cases hb:Nat.blt (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x) x<;>simp only [bcf,bct]
  · exact b2 x hx
  · rw [show r9 f (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x)=f6 (r9 f x) from funext fun r=>by have hd:=dm r;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]];exact h1 (b2 x hx)
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2',lo⟩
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
theorem aa9_in {l:L t} {b:L t} {x:t} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 rcases gm hb hx with hm | hm;cases hm;exact hm
def toC256 (l:L t):L (L (L t)):=toC16 (toC16 l)
def aa82 (cs:L (L (L t))) (i:Nat):Option t:=match aa8 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa92 {l:L t} {i:Nat} {x:t} (h:aa82 (toC256 l) i=some x):x ∈ l:=by
 unfold aa82 toC256 at h;cases hb:aa8 (toC16 (toC16 l)) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;exact aa9_in (aa9 hb) (p6 h)
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,_,n1,nl,_,ps,nx):=c
 bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa82 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else match rest with
   | []=>none
   | 0::tl=>if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,tl) else none
   | 1::tl=>if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,tl) else none
   | 2::tl=>if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,tl) else none
   | h::tl=>
    let i:=Nat.sub h 3
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.2.2.1 i with
     | some ct=>if k7b_2 c.2.1 pq a b z u v ct then some (some ct,ct0,ct1,ct2,tl) else none
     | none=>none
    else if ab0nx c pq a b z u v i then some (ct0,ct1,ct2,ct3,tl) else none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option ST->Option ST
 | none=>none
 | some st=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some st
  else ab2s c pq a b z u v st
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq:LN) (st:ST):Option ST:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some st))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option ST->Option ST
 | none=>none
 | some st=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some st else ab3 c rl a b z ka kb kR kz pq st
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q:LN) (st:ST):Option ST:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some st)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | y::bs,_::q,_::sfs,pk,st=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q st with | none=>none | some st'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) st'
 | _,_,_,_,st=>some st
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | x::as,_::q,_::sfs,pk,st=>
  match ab5 c rl s x p as q sfs pk st with | none=>none | some st'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) st'
 | _,_,_,_,st=>some st
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | some (_,_,_,_,hs')=>some hs' | none=>none
def k7b_0l (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c i0 i1 i2 i3 T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0l c i0 i1 i2 i3 T bm pn rm P Q ss hs'
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN) (Ws:L LN) (hs:LN):B:=
 let cs:=c.2.2.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC256 nx)
def u9o (R:LN) (T:Nat):Option u0->Prop | none=>True | some ct=>u9 R T ct
def stOk (R:LN) (T:Nat) (st:ST):Prop:=u9o R T st.1/\u9o R T st.2.1/\u9o R T st.2.2.1/\u9o R T st.2.2.2.1
theorem k7o_ok {R T ct k r a b o u v} (hc:u9o R T ct) (h:k7o k r a b (n0 o a b) u v ct=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 cases ct with | none=>cases h | some c=>exact v0 (R:=R) hc h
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
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ st,o=some st/\ab2 c rl pq a b z u v m (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ st,o=some st/\k7b_1 c rl s a b z ka kb kR kz pq (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0nx {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0nx q1 at h;dsimp only at h
 cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
 · rw [e2,bcf] at h
   cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
   | none=>rw [hp1] at h;cases h
   | some l=>cases hn1:aa82 (toC256 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1,hn1] at h;cases h
     | some sn=>
      rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
      have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
      have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
      rw [<-p2];apply x7 l sy
      have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
       have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
       exact hg _ (p2 ..▸nk)
      exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
 · rw [e2,bct] at h;cases h
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h
   · split at h <;> first | (cases h;exact ⟨h1,h0,h2,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h2,h0,h1,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h3,h0,h1,h2⟩) | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
     · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · cases h
   · split at h <;> first | exact k7o_ok h1 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h2 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h3 ‹_› | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
     · split at h <;> first | exact ad0nx ht hn nk ‹_› | cases h
theorem ab2_pres {R T t k nx rl pq a b z u v m st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2 (q1 t k nx) rl pq a b z u v m (some st)=some st'):stOk R T st':=by
 unfold ab2 at h;dsimp only at h;split at h
 · cases h;exact hs
 · exact ab2s_pres ht hs h
theorem k7b1_pres {R T t k nx rl s a b z ka kb kR kz pq st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:k7b_1 (q1 t k nx) rl s a b z ka kb kR kz pq (some st)=some st'):stOk R T st':=by
 unfold k7b_1 at h;dsimp only at h;split at h
 · cases h;exact hs
 · unfold ab3 at h;obtain ⟨_,g3,c4⟩:=ab2x h;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
   exact ab2_pres ht (ab2_pres ht (ab2_pres ht (ab2_pres ht hs c1) c2) c3) c4
theorem ab4_pres {R T t k nx rl s x y kR p q st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab4 (q1 t k nx) rl s x y kR p q st=some st'):stOk R T st':=by
 unfold ab4 at h;obtain ⟨_,g3,r4⟩:=ab4x h;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 exact k7b1_pres ht (k7b1_pres ht (k7b1_pres ht (k7b1_pres ht hs r1) r2) r3) r4
theorem ad2 {R T t k nx s x y kR o u v p q st ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hst:stOk R T st) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q st=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m st' st'' ex},stOk R T st'->ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some st')=some st''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m st' st'' ex hs' hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk hs' br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {st1 st2},stOk R T st1->uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some st1)=some st2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz st1 st2 hs1 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨s3,g3,c4⟩:=ab2x h4;obtain ⟨s2,g2,c3⟩:=ab2x g3;obtain ⟨s1,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
  have hs1':=ab2_pres ht hs1 c1;have hs2':=ab2_pres ht hs1' c2;have hs3':=ab2_pres ht hs2' c3
  cases u<;>cases v
  · exact cbr hs3' (ac4 hkR kz) (ep false false) c4
  · exact cbr hs2' (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr hs1' (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr hs1 (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨s3,g3,r4⟩:=ab4x hpk;obtain ⟨s2,g2,r3⟩:=ab4x g3;obtain ⟨s1,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 have hr1:=k7b1_pres ht hst r1;have hr2:=k7b1_pres ht hr1 r2;have hr3:=k7b1_pres ht hr2 r3
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) hst (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) hr1 (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) hr2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) hr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {R T t k nx} {rl:Nat} {s P Q:LN} {x:N4} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 (q1 t k nx) rl s x p ws ww (ab1 ws) pk st=some ho->stOk R T ho/\∀ w ∈ ws,ac9 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ hst _ _ _ hgo;unfold ab5 at hgo;cases hgo;exact ⟨hst,fun _ hw=>(by cases hw)⟩
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases pe:ab4 (q1 t k nx) rl s x hd (Nat.lor pk sf) p q st with | none=>rw [pe] at hgo;cases hgo | some st'=>
     rw [pe] at hgo;dsimp only at hgo
     have hst':=ab4_pres ht hst pe
     obtain ⟨hho,ihw⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo)
     refine ⟨hho,fun w hw=>?_⟩
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,st,st',hst,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st1,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=ihw w hw
       exact ⟨a,b,k',h1,h2,hh1,p'.trans (by rw [mp];exact perm_middle.symm),k'',e'⟩
theorem ad4 {R T t k nx} {rl:Nat} {s P Q:LN} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 (q1 t k nx) rl s p ws ww (ab1 ws) pk st=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x y\/ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases bk0:ab5 (q1 t k nx) rl s hd p tl q (sf::sfs) pk st with | none=>rw [bk0] at hgo;cases hgo | some st'=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 (q1 t k nx) rl s hd p tl q (ab1 tl) pk st=some st':=st1▸bk0
     obtain ⟨hst',hbk⟩:=ad3 ht tl q p pk st st' hst hq htl hkP bk
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk y hy';exact .inl ⟨a,b,k',h1,h2,hh1,(Perm.cons x.1 p').trans hm,k'',e'⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk x hx';exact .inr ⟨a,b,k',h1,h2,hh1,(Perm.cons y.1 p').trans hm,k'',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩) (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx i0 i1 i2 i3 s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (hi0:u9o R T i0) (hi1:u9o R T i1) (hi2:u9o R T i2) (hi3:u9o R T i3) (h:ab8 (q1 t k nx) i0 i1 i2 i3 T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=(p0_eq ..).trans (an.mpr ⟨x,hx,Nat.beq_refl x⟩);rw [pr.2] at this;cases this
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
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->stOk R T h1->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hh1 hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hh1 hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 ht (k:=k) (nx:=nx) (rl:=s.length - 2) wi s [] 0 (i0,i1,i2,i3,hs) ho' ⟨hi0,hi1,hi2,hi3⟩ fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hh1 hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hh1 hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC256 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
 have hi:∀ i,u9o R T (aa8 (toC16 t.cuts) i):=aa8_u9o (ht rfl).1
 have lp:∀ (Ws:L LN) hs,k7b_0l (q1 t k nt) (aa8 (toC16 t.cuts) 0) (aa8 (toC16 t.cuts) 1) (aa8 (toC16 t.cuts) 2) (aa8 (toC16 t.cuts) 3) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0l at hl;cases h1:ab8 (q1 t k nt) _ _ _ _ T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) (hi 0) (hi 1) (hi 2) (hi 3) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+512,ws)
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
abbrev LA:=@LevelN_append
set_option maxRecDepth 20000 in
def g_bank:List (List Nat):=[[0xaaaaaaaa00000000,0xf0f00000f0f00000,0xffaaffaaffaaffaa,0xffaaffaaff00ff00,0x3333333300000000,0xffff0000,0xff000000ff000000,0xaaaaaaaa,0xffaaffaa00000000,0xa0aaaaa0a0aaaaa,0xa0a0a0a0a0a0a0a0,0xffccffccffccffcc,0xcccccccceeeeeeee,0xffffffffff00ff00,0xf0f00000f0f0000,0xa0a0a0a0a0a0a0a],[0xeeeeeeeeeeeeeeee,0xffaaffaa,0xaa00aa00aa00aa,0x5555555500000000,0xeeeeeeeecccccccc,0x88888888aaaaaaaa,0xff00ff00,0xffffffffcccccccc,0xf0affaa0f0affaa,0x55005500ff00ff00,0xffaa0000ffaa0000,0x2222222200000000,0xf5f50000f5f50000,0xffff000000000000,0xf000f000f000f00,0x2222222222222222],[0xffffffffff000000,0xaaaaaaaa0000aaaa,0xaaaa0000aaaa0000,0xccccccccffeeffee,0xff000000ff00,0xffffffffaaaaaaaa,0xeeeeeeee00000000,0xff00ff00000000,0x55550000ffff0000,0xaaaaaaaa00aa00aa,0x55555555aaaaaaaa,0xaaaaaaaa88888888,0xff000000ff0000,0xcccc0000cccc0000,0xf000f000f000f000,0xffffccccffffcccc],[0xc0c0c0c0c0c0c0c0,0xff22ff22ff00ff00,0x3300330033003300,0x3333000033330000,0xffaaffaaff00ffaa,0xff33ff33ff00ff00,0xffeeffeeff00ff00,0xaa00aa,0xaaaa0000ffff0000,0xcc000000cc000000,0xcccc0000ffff0000,0xccccccccffffcccc,0xffff0000ff000000,0xa0a0aaaaa0a0aaaa,0xfafafafafafafafa,0xffffaaaaffffaaaa],[0xff0affaaff0affaa,0x8888888888888888,0xff00ff0000000000,0xaaaaaaaaaa00aa00,0xee00ee00ee00ee,0x550000ffff0000,0xaa00aa00000000,0xffaaaaaaffaaaaaa,0xffaaffaa0000ffaa,0x5f5f00005f5f0000,0x33003300000000,0xc0c0c0c0c0c0c0c,0xe0eeeee0e0eeeee,0xf5f55555f0f00000,0xffffffff55550000,0x4444444444444444],[0xf0a0f0a0f0a0f0a0,0x5544554455445544,0xeeeeeeee,0xff00ff00ffaaffaa,0xaa00aa00aa00aa00,0xccccccccffccffcc,0xcc00cc00ee00ee,0x5555000055550000,0xfcfcfcfcfcfcfcfc,0xf0f0f000f0f0f0,0xffffffff00aa00aa,0xeeeeaaaaeeeeaaaa,0xffccccccffcccccc,0xffccffcc00000000,0xffaa0000ff000000,0xf0a0f0a0f0a0f0a],[0xccccffccccccffcc,0xaaaaffff00000000,0xfff0f0f0fff0f0f0,0xf000f000f000f0,0xf0f0c0c0f0f0c0c0,0xfcfcccccfcfccccc,0xa0aaaaa00000000,0xff000000ffff0000,0xcccccccccceeccee,0x3333333333003300,0x5555555544444444,0xffffff00ffffff00,0xf8f8f8f8f8f8f8f8,0xc8c8c8c8c8c8c8c8,0xceceeeeececeeeee,0xeeeecccceeeecccc],[0xff55ff55ff00ff00,0xeaeaeaeaeaeaeaea,0xffff000055550000,0xcceecceecceeccee,0xeeeeeeeecccceeee,0xff55ff5500000000,0xfffff0f0fffff0f0,0xff88ff88ffaaffaa,0xffccffccffeeffee,0xbbbbbbbbaaaaaaaa,0xaaaaaaaaaaaa,0xf0000000f0000000,0xfcccfcccfcccfccc,0xffcc0000ffcc0000,0xffccffcc,0xcccccc00cccccc],[0xc0f0c0f0c0f0c0f0,0x11110000ffff0000,0xff22ff22ff22ff22,0xaaaa000000000000,0xcc00cc00cc00cc00,0x5500550055005500,0x11001100ff00ff00,0xaaaa0000,0xffffffffffccffcc,0xaa88aa88aa88aa88,0xf0affaa00000000,0xeeeeeeee0000eeee,0xff00ff00cc00cc,0xcccccccc44444444,0xfc00fc00fc00fc00,0xffaaaaaaff000000],[0xffaa0000,0xf5f5555500000000,0xddccddccffccffcc,0xff550000ff550000,0xffaa000000000000,0xa0aaaaa,0xaaaaaa00aaaaaa,0x3f003f003f003f00,0xf0f00000f0f0,0x202222202022222,0xe0e0e0e0e0e0e0e0,0x5555555555005500,0xee00ee00cc00cc,0xffeeffeeffeeffee,0xaaaaaaaaffaaffaa,0xc0c00000c0c00000],[0xf5f00000fff00000,0xf0f50000f0f50000,0xffaaffaaff000000,0xe0e0e0e0e0e0e0e,0x55005500ffaaffaa,0xffaa0000ffaa,0xffeeffeeffccffcc,0x88888888aaaa8888,0xffffff00ff00ff00,0x22222222,0xddccddccddccddcc,0xffeeffeecccccccc,0xf00ff000f00ff00,0xf300f300f300f300,0x3333222233332222,0xf0a00000f0a00000],[0xffffffff0a0aaaaa,0xcccccccceeeecccc,0xffeeffee00000000,0xff00ff00ffffff00,0xdd00dd00ff00ff00,0xcc00cc00ff00ff00,0x22002200220022,0xffffcccccccccccc,0xaa00aa00aaaaaaaa,0xff00ff00aa00aa,0x30f0f0f030f0f0f0,0xfdfdccccfdfdcccc,0xa00aa000a00aa,0xffaaffaaff88ff88,0xffffffffaaaa0000,0xeeaaaaaaeeaaaaaa],[0xf0000000f000000,0xff333333ff000000,0x55005500000000,0xaaaaaaaaffffaaaa,0xccccccccceceeeee,0xff0affaaff00ff00,0xeeee0000eeee0000,0xffaaff00ffaaff00,0xccc0c0c0ccc0c0c0,0xff00f000ff00f000,0x88aa88aa88aa88aa,0xa8a88888a8a88888,0x8888aaaa8888aaaa,0xffffffffff550000,0xf0affaa,0xaaaaaaaaaa000000],[0x3322332200000000,0xa0a0a0a0ffa0ffa0,0xf5a0f5a0ffa0ffa0,0xffaaff00ff00ff00,0xff00ff0055005500,0x1111111100000000,0xffccffcccccccccc,0xaa00aaaaaaaaaa,0xccffccffcccccccc,0xc0ccc0ccc0ccc0cc,0xfcfc0000fcfc0000,0xf0f000f0f0f000f0,0xdddd0000ffff0000,0xffaaffaa55005500,0xeeee0000cccc0000,0xf0fffff0a0aaaaa],[0xff00ffff00ff00,0xff55ff00ff55ff00,0x5555ffff00000000,0xfffffffff5f50000,0xeeeeeeee44444444,0x55005500ff005500,0xffff0000cccc0000,0xa0a00000a0a00000,0x3322332233223322,0xc0c0ccccc0c0cccc,0xff00cc00ff00cc00,0xffaafaaaffaafaaa,0xf0a0ffaaf0a0ffaa,0xffaaffaaffaa,0xffa0ffaaffa0ffaa,0xaaaa888888888888],[0x33330000,0xa0a00000a0a0000,0x3322332233003300,0xaaffaaffaaaaaaaa,0xa0a0a0a0f0f0f0f0,0xddddddddcccccccc,0xc000c000c000c000,0xc0ccccc0c0ccccc,0xf3f30000f3f30000,0xcc00ff00cc00ff00,0xffcc0000ffcc,0xbbaabbaabbaabbaa,0x3333333333000000,0xffaaffaacc88cc88,0xff550000ffff0000,0xffeeffee],[0x2222222200002222,0xeeeecccc00000000,0xaa000000aa0000,0xf5f5f5f5f0f0f0f0,0x3333000000000000,0xc0000000c0000000,0xf0ff0000f0ff0000,0x5050505050505050,0x3f3f00003f3f0000,0xfff00000fff0000,0xff003300ff003300,0xc4c4c4c4c4c4c4c4,0xcccc0000cccc,0xfff0fff0fff0fff0,0xff0f0000ff0f0000,0xfdfddddd00000000],[0xaaffaa,0xddccddccffeeffee,0xf0f0f0f0a0a0a0a0,0xeecceecceecceecc,0xf0a00000f0a0000,0xcc88cc88ffaaffaa,0x88008800aa00aa,0xffffffff33330000,0x3333333322222222,0x2222aaaa0000aaaa,0xeaeeeaeeeaeeeaee,0xfcf0f0f0fcf0f0f0,0xf000ff00f000ff00,0xff000f00ff000f00,0xfff00000fff00000,0xcfcccfcccfcccfcc],[0xf8f8c8c8f8f8c8c8,0xf0f0f000f0f0f000,0xccffccccccffcccc,0xf4f4f4f4f4f4f4f4,0xffff0c0cffff0c0c,0xfffffffffff00000,0xf1f10000f1f10000,0xeeee0000,0xcc00cc00ff00cc,0xccccccccffeecccc,0xa0a0a0a000a000a0,0xf0f0f0f0a0a0a0a,0xffffffffffcc0000,0x55555555ffff0000,0xff330000ff000000,0xfdfdddddcccccccc],[0x44444444eeeeeeee,0xffffff00000000,0xaa00aa00880088,0xcccceeeeeeeeeeee,0xeeeecccccccccccc,0xffffffffffaaffaa,0x55555555ff00ff00,0xaa00aa00,0x5f5f55550f0f0000,0xccccffff00000000,0xffff5555ffff0000,0xeeee0000ffff0000,0xffffffffeeeeeeee,0xffffffffaa00aa00,0xc0c00000c0c0000,0xfcfcfc00fcfcfc],[0x3300000033000000,0xfff0ccc0fff0ccc,0xf3f03300f3f03300,0xffff3300ffff3300,0xff0cff0cff0cff0c,0xff0affaaff000000,0xaaaaaaaaa0a00000,0xfdfdcccc00000000,0xa0a00000ffa00000,0xceceeeeecccccccc,0xfff5ff00fff5ff00,0xcccccccc00440044,0xaaffaa00aaffaa,0xffaaffaa00aa00aa,0xffff0000ff550000,0xffeeffccff00ff00],[0xa0a00000f0f00000,0xffaa0000ffff0000,0x55555555aaaa0000,0xffccffcc0000ffcc,0xdddddddd00000000,0xff0000,0xaaaaaaaaff00ff00,0xcceecceecccccccc,0xffffffff55005500,0x55445544ffccffcc,0xf0f0ffffa0a0aaaa,0xffccffcc55445544,0xffcc0000ffff0000,0xf5f5f0f0f5f5f0f0,0xa0a0f0f0a0a0f0f0,0x3f00ff003f00ff00],[0xf0303030f0303030,0xccccccc0ccccccc,0xccc0ccc0ccc0ccc,0xff00aa00ff00aa00,0xff00aa00ff00aa,0xf0fff0f0f0fff0f0,0xf000f0f0f000f0f0,0xf4f44444f4f44444,0x3333330033333300,0xf5f5c4c4f5f5c4c4,0xffff0000ffff00,0xff33ff00ff33ff00,0xafaaaaaaafaaaaaa,0xfdfcccccfffccccc,0xffaaffaa0000ff00,0xff0affaa],[0xa0affff00000000,0xff22ff2200000000,0x330033ff00ff00,0xf0f50055f0f00000,0xffff000000550000,0xaa88aa88aaaaaaaa,0xffccffccffffffcc,0x99999999aaaaaaaa,0xffeeffeeffccffee,0xe0e0eeeee0e0eeee,0x7777000055550000,0x7700770055005500,0x2222000022220000,0xaa00aa0000000000,0xaaaaaaaaaa88aa88,0x3300330000000000],[0xddddccccffffcccc,0xf5f00000f5f0000,0xaaaaaaaa8888aaaa,0xaabbaabb00000000,0xffff0000aaaa0000,0xaa22aa22aa00aa00,0xff00ff00cc00cc00,0xc0ccccccc0cccccc,0x2a2a2a2a2a2a2a2a,0x5500000055000000,0x3030303030303030,0xffccaa88ffccaa88,0x300030003000300,0xbbbbaaaabbbbaaaa,0xf3f3f0f0f3f3f0f0,0x3333303033333030],[0xf888f888f888f888,0xc8fac8fac8fac8fa,0xf0f0c0c0f0f0c0c,0x330000003300,0xf3f0f3f0f3f0f3f0,0xfff00000fff0,0x33000000330000,0xcc00cc00cc00cc,0x550000005500,0xbbaaaaaabbaaaaaa,0xbbaabbaaffaaffaa,0xf1f00000fff00000,0x6666666644444444,0xf5a00000ffa00000,0xceceeeee00000000,0xff02ff22ff02ff22],[0xf1f11111f0f00000,0xff22ff22ff00ff22,0x55555555ffaaffaa,0x55005500aa00aa,0xffffffff000a00aa,0x5555555555000000,0x5544ffcc5544ffcc,0xeeeeee00cccccc,0x7744774455445544,0x77227722ff00ff00,0xa0f0a0f000f000f0,0xaaaaaaaaffff0000,0xddddddddeeeeeeee,0xff22ffaaff00ffaa,0xb0bbbbb0a0aaaaa,0xececeeeeececeeee],[0xf5f55555f5f05500,0xa0aaaaa0f0faaaa,0xeeeeeeeeeeee,0x7777555500000000,0x55000000ff0000,0xffffffffffaa0000,0xaaaa00aaaaaa,0xaa00aaffff00aa,0xaa00aa000000aa,0x3333333311110000,0x7777333355550000,0xf5f0f5f0fff0fff0,0x8888888888aa88aa,0xa0a00000f0f0000,0x8888aaaaaaaaaaaa,0x88880000aaaa0000],[0x4444444455554444,0xaaaaaa0000aaaa,0xee00ee00ee00ee00,0x55ff55ff00000000,0xeeeaeaeaeeeaeaea,0xfaf0faf0faf0faf0,0xc000ff00c000ff00,0xc0cc0000c0cc0000,0xaf00af00af00af00,0x2222aaaa2222aaaa,0x3300ff003300ff00,0xcccc00cccccc00cc,0xf3000000f3000000,0x303000003030000,0xf0c0f0c0f0c0f0c,0x7777444477774444],[0xf444f444f444f444,0xa0afafa0a0afafa,0x3b0a3b0a3b0a3b0a,0xffff00ccffff00cc,0xff330000ff330000,0xff00ffccff00ffcc,0xff0fff00ff0fff00,0xffff0f00ffff0f00,0x300ff000300ff00,0xffeeeeeeffeeeeee,0xa0fffff00000000,0xdd88dd88ffaaffaa,0xf5f555550a0aaaaa,0x202333300000000,0xf7f73333f5f50000,0x55aa55aaff00ff00],[0x88cc88cc00cc00cc,0xcc33cc33ff00ff00,0xcccccc00eeeeee,0xcfceffeecfceffee,0x302332203023322,0xf0f5005500000000,0xffeeffeeccccffee,0xffee0000cccc0000,0xe0e0c0c0e0e0c0c0,0xcccccccccc44cc44,0xf5f50000f0f00000,0xffceffeeffceffee,0xf5f55555f4f44444,0xf5f55555c4c44444,0xce00ee00ce00ee,0xa0a0000ffff0000],[0xeeeeeeeeeecccccc,0xee00ee00cc00ee,0xff88ff88ffaaff88,0x1f1f00001f1f0000,0x5500ff00ff00ff00,0xaaaaaa00000000,0x88aa88aaaaaaaaaa,0x88aa88aa88888888,0xcc00cc00ee00ee00,0xaaaaaa,0xffeeccccffeecccc,0x33bb33bb00aa00aa,0xff55ff55cc44cc44,0xaaaaaaaa88aa88aa,0x5500550077007700,0x2233223300000000],[0xffaaff00,0x2222333300000000,0xaa00aa22aa22aa,0xffaaffff00000000,0xff55ff55ffaaffaa,0xbb00bb00aa00aa,0x5f0055005f005500,0x22aa22aa00aa00aa,0xffffffff11110000,0xff55ff55ff44ff44,0xcccccccceecceecc,0xeeeeeeeecceeccee,0xeeeeeeeeeecceecc,0xaa00aa00ff00aa,0xaaaa0000ffaa0000,0xffffffff22222222],[0x2222222200220022,0xaaffaaff00000000,0xffffffff33003300,0xccffccff00000000,0x55ff55ff00aa00aa,0xffaaffaaaaaaaaaa,0xffffaaaaaaaaaaaa,0xaa00aa00ff00ff00,0x33003300,0xccc00000ccc00000,0xf0a0a0a0f0a0a0a0,0x2e2e2a2a2e2e2a2a,0xe2e2eaeae2e2eaea,0xf300ff00f300ff00,0xc000ccccc000cccc,0xa0f0f0f0a0f0f0f0],[0x222a2a2a222a2a2a,0xfa00fa00fa00fa00,0xeaaaeaaaeaaaeaaa,0x3f0000003f000000,0xc0000000c000000,0xafaaafaaafaaafaa,0xcc0c0c0ccc0c0c0c,0x3300220033002200,0x33002200330022,0xcccc8888cccc8888,0xffcceeccffcceecc,0xf0fff0faf0fff0fa,0xffccf0c0ffccf0c0,0xafafaaaaafafaaaa,0xf8f88888f8f88888,0x8888f8f88888f8f8],[0xf4f4c4c4f4f4c4c4,0x4444f4f44444f4f4,0xfafac8c8fafac8c8,0xc8c8fafac8c8fafa,0x3b3b0a0a3b3b0a0a,0xc0cff0c0c0cff0c,0xff0c0c0cff0c0c0c,0xfcfc0000fcfc,0xff000c00ff000c00,0xc00ff000c00ff00,0xccffcc00ccffcc,0xeafaeafaeafaeafa,0x2a0a2a0a2a0a2a0a,0xaaaa8888aaaa8888,0x5555444455554444,0xa0a2a2a0a0a2a2a],[0xffcccc00ffcccc,0xff00cc00ff00cc,0xfaaafaaafaaafaaa,0xaaa0aaa0aaa0aaa,0xa888a888a888a888,0x5444544454445444,0xf0f0fff0f0f0fff0,0xf0fff000f0fff0,0xfafaaaaafafaaaaa,0x5454444454544444,0xfff0ff00fff0ff00,0xf0f0ff00f0f0ff00,0xccccddccccccddcc,0xfc00ff00fc00ff00,0xcccccfcccccccfcc,0xffeeaaaaffeeaaaa],[0xfcffccccfcffcccc,0xf0000000f00,0xfffafafafffafafa,0xffaaffaaf0a00000,0x55544444fffccccc,0xa0affaa000affaa,0xeeeeeeeee4e40000,0xe4e4e4e4e4e4e4e4,0xfcfdccdd00000000,0xcccccccccfceffee,0xa0aaaaa0a000000,0xf5f55555f5000000,0x3333333331310000,0xeeeeeeee4444eeee,0xf0effee0f0effee,0x110000ffff0000],[0xffeeffee0000ffee,0xffee0000ff000000,0xf1f0f1f0fff0fff0,0xffeeeeeeff000000,0xe00ee000e00ee,0x44444444eeee4444,0xff22ff220000ff22,0xff220000ff000000,0xff222222ff000000,0xfdfdddddf0f00000,0xeca0eca0ffa0ffa0,0xffaaffaa55aa55aa,0x3322332211001100,0x3322ffaa0000ffaa,0xffffffff0f0affaa,0xffaa00aaffaa],[0xccdd0000ffff0000,0xcccccc00eeffee,0xffeecccc00000000,0xffeecccccccccccc,0xff773333ff550000,0xdd88dd88ff00ff00,0xaaffaa0000ff00,0xcc88cc88ff00ff00,0xffee0000ffcc0000,0xffeeaaaaffcc0000,0xffeeeeeeffcccccc,0xddddddddaaaaaaaa,0xfff5ff55fff0ff00,0xf5f45544f5f45544,0xfff5ff5500000000,0x3302332233023322],[0xff0affaa00000000,0xccccccccffceffee,0xa0aaaaaffffaaaa,0xa0aaaaa0000aaaa,0xcccecceeccceccee,0xa0a00000aaaaaaaa,0xf5f50000ffff0000,0x3333333302022222,0xccccccccc4c44444,0xff00ff00ff0affaa,0xfff5ff55ff00ff00,0xf5f55555f5005500,0xff0affaaff00ffaa,0xececeeee00000000,0xa0a00000ffff0000,0xeeeeee00eeeeee],[0xee00eeeeeeeeee,0xeeeeeeee00ee00ee,0xee00ee00000000,0xeeeeeeeeee00ee00,0xeeeeeeeeffffeeee,0x22002200000000,0x222222222222,0x2222222222002200,0x22222222ffff2222,0xf5a0f5a0f5a0f5a0,0x33333300000000,0xffaaffaaffffffaa,0x550055ff00ff00,0xcceeccee00000000,0xff55ff5500aa00aa,0x5555555500aa00aa],[0xcceecceeeeeeeeee,0xcceecceeccccccee,0xee00cc00ee00cc,0xe0e0c0c0e0e0c0c,0xf0f00000f5f50000,0xaaaa0000aa000000,0xffffaaaa55550000,0x1111000033330000,0xaaaa2222aaaa,0xeecceecccccccccc,0xaa00aaff00ff00,0xbbbbaaaa33330000,0xffeeccccffcccccc,0xaa00aa00aa,0xffffffff8888aaaa,0xff33ff00],[0x5555555533330000,0xcccccccc44ee44ee,0xccccccccee44ee44,0xcccccccc00ee00ee,0xcccccccccceeeeee,0x5500ff000000ff00,0xaa88aa88ffccffcc,0xff555555ff000000,0x5577557700000000,0x7777777755445544,0xccccccccff00ff00,0xffff0000ffcc0000,0x330033ffccffcc,0x5555555566666666,0xaa00aa0088008800,0xa0aaaaa08088888],[0xff888888ffaaaaaa,0x88008800aa00aa00,0xffccffccddccddcc,0xeecceecceeeeeeee,0x2222222233332222,0xffa00000ffa00000,0x5f5f555500000000,0x33003333003300,0xffee0000ffee0000,0xeeeeffff00000000,0xff11ff11ff00ff00,0x55aa55aa55aa55aa,0xbb33bb33aa00aa00,0x33223322,0x55ffff00000000,0xffffffff00550000],[0xffff0000ffaa0000,0xaaffff00000000,0xffffffffddccddcc,0x3333333311001100,0x7733773355005500,0xeeeecccc,0xbbbb3333aaaa0000,0xddddccccddddcccc,0xffffffffddddcccc,0xffffffffff55ff00,0xaa00ff00000000,0xff00ff00550000,0xeeeeffffcccccccc,0xffaaffffff00ff00,0xee00ee00cc00cc00,0xff55ff00ffffff00],[0xbbaabbaa33003300,0xff00ff00aa00aa00,0xff00ff00aaaaaaaa,0xcccc0000eeee0000,0xeeeeccccffffcccc,0xffaaff00ffffff00,0xffffffff55445544,0x33ffff00000000,0xff33ff00ff00ff00,0xffccff00ffffff00,0x88888888aa88aa88,0xffccccccffffcccc,0x5555444444444444,0xff000000000000,0x22eaeaea22eaeaea,0xaaf0faf0aaf0faf0],[0xeeee2a2aeeee2a2a,0x2e2eaaaa2e2eaaaa,0xf0aaa0aaf0aaa0aa,0xf00cf000f00cf00,0xff0f0f00ff0f0f0,0x33003f0033003f00,0x5a5a5a5a5a5a5a5a,0xfa000000fa000000,0xaf000000af000000,0x3fff00003fff0000,0xc0ff0000c0ff0000,0xc000cc00c000cc00,0xccc00000ccc0000,0xf0003000f0003000,0xf0003000f000300,0xf3330000f3330000],[0x3f3300003f330000,0xf3003300f3003300,0xc0cc00ccc0cc00cc,0x3f0033003f003300,0xf0fcfcfcf0fcfcfc,0x50f050f050f050f0,0xc000c000c000c00,0x5000500050005000,0xcf00cf00cf00cf00,0xff33ff22ff33ff22,0xcc00dd00cc00dd00,0xaaffaaaaaaffaaaa,0xeeaaeeaaeeaaeeaa,0x8f808f808f808f8,0xc8f8c8f8c8f8c8f8,0x88f8f8f888f8f8f8],[0xf8f8f888f8f8f888,0xf8f888f8f8f888f8,0xf888f8f8f888f8f8,0xc4f4c4f4c4f4c4f4,0xf4444444f4444444,0x44f4f4f444f4f4f4,0xf4f4f444f4f4f444,0xf4f444f4f4f444f4,0xf444f4f4f444f4f4,0xfbc8fbc8fbc8fbc8,0xf8c8f8c8f8c8f8c8,0xfac8c8c8fac8c8c8,0xc8c8c8fac8c8c8fa,0xc8c8fac8c8c8fac8,0xc8fac8c8c8fac8c8,0xa0a3b0a0a0a3b0a],[0xf4c4f4c4f4c4f4c4,0xf5c4c4c4f5c4c4c4,0x3b3b3b0a3b3b3b0a,0xc4c4f5c4c4c4f5c4,0xc4f5c4c4c4f5c4c4,0x7744774477447744,0xbb88bb88bb88bb88,0xbbbb8888bbbb8888,0x88f888f888f888f8,0x44f444f444f444f4,0xfac8fac8fac8fac8,0xafa0afa0afa0afa,0xfa0afa0afa0afa0a,0xfafa0a0afafa0a0a,0xf5c4f5c4f5c4f5c4,0xc0c0ffc0c0c0ffc0],[0xff000300ff000300,0xff0c0000ff0c0000,0xff0c0000ff0c,0xfffff300fffff300,0xf3000000f300,0xcff00000cff0000,0xff000c00ff000c,0xfff3ff00fff3ff00,0xf3f3f300f3f3f300,0xcff0c0c0cff0c0c,0x33cc33cc33cc33cc,0xf0f0f0c0f0f0f0c0,0xc0f0f0f0c0f0f0f0,0xf0f0c0f0f0f0c0f0,0x3333cccc3333cccc,0xfafaeaeafafaeaea],[0xfcccccccfccccccc,0xccccfcccccccfccc,0xff00ff00ff00ff0,0xccfcccccccfccccc,0xf0ff0f00f0ff0f0,0xfcfcfcccfcfcfccc,0xc0f0c0c0c0f0c0c0,0xffc0ffc0ffc0ffc0,0xffffc0c0ffffc0c0,0xfc00fc00fc00fc,0x3000300030003000,0x30003000300030,0x3030000030300000,0x303000003030,0xffffcc00ffffcc00,0x33ff000033ff0000],[0xf0c0f0c0f0c0f0c0,0xffffffccffffffcc,0xccff0000ccff0000,0xffccff00ffccff00,0xc0c0f0f0c0c0f0f0,0xfffff000fffff000,0xf0000000f000,0xaafaaafaaafaaafa,0xaa0aaa0aaa0aaa0a,0xccfcccfcccfcccfc,0xf0000000f00000,0xffff00f0ffff00f0,0xf0000000f0,0xff00f000ff00f0,0xaaaafafaaaaafafa,0xaaaa0a0aaaaa0a0a],[0xccccfcfcccccfcfc,0xff00fff0ff00fff0,0xffeefaeaffeefaea,0xbbaabaaabbaabaaa,0xfbaafaaafbaafaaa,0xf0a0a0a0f0a0a0a,0xfffcfcfcfffcfcfc,0xfffcf0f0fffcf0f0,0x3300300033003000,0xf300f000f300f000,0xfcff0000fcff0000,0x3333030033330300,0xffccfcccffccfccc,0xf0c0c0c0f0c0c0c,0xf3f0f0f0f3f0f0f0,0x3330303033303030],[0xcfcccccccfcccccc,0xf0f0f000f0f0f00,0xffaaffaaffa00000,0xe4e44444e4e44444,0xe00eeffff00ee,0x2023333f5f50000,0xaaaaaaaa000a00aa,0xff223322ff000000,0x5f0affaaff00ff00,0xce00eeffff00ee,0xffceeeeeff000000,0xffffffff000affaa,0xb1a0b1a0ffa0ffa0,0xe4e44444eeeeeeee,0xeeeeeeeee4e44444,0xffffffff000e00ee],[0xff0effeeff00ff00,0xe0e0000ffff0000,0xe0eeeee0000eeee,0xe0eeeee0f0feeee,0xfda0fda0ffa0ffa0,0xfdf00000fff00000,0x20222220f0f2222,0xf5a00000ffa0,0xf5a0f5a000000000,0xffa0ffa0,0xeca00000ffa00000,0xf5a0f5a0ffa0f5a0,0xffffffaaf5f50000,0xa0affaa00000000,0x55554444fdfdcccc,0x5757777700000000],[0xeeeeeeeeececcccc,0xffaaffaaffa0ff00,0xffffffaaf0f50000,0xffaaffaaf5a05500,0xffff00000f0a0000,0xf0a0000ffff0000,0xf0affaaffffffaa,0xf0affaa0000ffaa,0xf0affaa0f0fffaa,0x33aa33aa00aa00aa,0xff00ff0000aa00aa,0xf0a00000f0f00000,0xfffaaaaafff00000,0xffaaffaa5f005500,0xff22ff2255005500,0xffccffcc00ee00ee],[0xceceeeeeeeeeeeee,0xc4c44444e4e44444,0x55aa55aa77887788,0xfff5ff55ccc4cc44,0xf5f55555cccccccc,0x6666000055550000,0x7788778855aa55aa,0xff02ff22ff00ff00,0xffceffeeff00ff00,0xceceeeeeffffeeee,0xceceeeee0000eeee,0xfdfdddddfd00dd00,0xaffaa000affaa,0xffceffeecccccccc,0xff0affaaffffffaa,0xff0affaa0000ffaa],[0xccccccccccceccee,0xfffdffddcccccccc,0xa00aaffff00aa,0xff0a0000ff000000,0xff0aaaaaff000000,0xffccffccffceffee,0xfff55555ff000000,0xfdfdddddfdccddcc,0xceceeeeecccceeee,0xc4c44444f5f54444,0xf5f55555f5f00000,0xceceeeeecfcfeeee,0xff0affaaff0fffaa,0xf4f44444f5f54444,0x22ee22ee00ee00ee,0xe0f0e0f000f000f0],[0xf0fffff0e0eeeee,0xff0effeeff0effee,0xe0eeeee00000000,0xffffffff0e0eeeee,0xe0eeeee,0xf1f1111100000000,0xeeeeeeeeee000000,0xeeeeee0000eeee,0xeeee444444444444,0xfdf0fdf0fff0fff0,0x20f020f000f000f0,0xececffffa0a0a0a0,0xfffdffccfffdffcc,0xfd00cc00fd00cc,0xceceffff0a0a0a0a,0x44cc44cc44ee44ee],[0x5500550055aa55aa,0xcc88ffaaffaaffaa,0xffaaffaacc88ffaa,0x11000033330000,0xf0fffff0f0affaa,0xccddccccffffcccc,0xffaacc88cc88cc88,0xcc88cc88ffaacc88,0xf0fffff000a00aa,0xf0f00000fff50000,0x55aa55aaffaaffaa,0xcc44cc44ee44ee44,0xeeeeccccee00cc00,0x5f5fffff0a0a0000,0xf5f5ffffa0a00000,0xccccccccffeeffcc],[0xcc00cc00ee00cc,0x4444cccc4444eeee,0xff110000ff330000,0x3322000033000000,0xcc88ffaacc00ff00,0xffaaffaacc00cc00,0xa0a0a0a0aaa0aaa0,0x5555ffffaaaaaaaa,0x55550000aaaa0000,0xaaaa000055550000,0x1111111122222222,0x5555555522222222,0x303333302022222,0xcccccccc4444eeee,0xccccccccee00ee00,0xcccccccc0000eeee],[0xff00ff0055aa55aa,0xfdfdddddfcfccccc,0x3131111130300000,0xf5005500f00000,0x5566556655665566,0x55445544ffff5544,0x2002200020022,0xaaaaaaaaaa880000,0x7777555577005500,0x8800aaaaaaaaaa,0xaaaaaaaa008800aa,0xff88ffaaffaaffaa,0xffaaffaaff88ffaa,0xffaaaaaaff888888,0xaaaaaa00888888,0xffffffffceceeeee],[0x2022222,0xaaaaaaaaaa888888,0xaaaaaaaa00880088,0xff00ff33cc33cc,0xb0b0bbbba0a0aaaa,0xe0e00000f0f00000,0xe0e00000f0f0000,0x1f1f11110f0f0000,0x88888800aaaaaa,0xdd005500ff005500,0x202222200000000,0x3b3bbbbb0a0aaaaa,0x80888880a0aaaaa,0x3131111100000000,0xaa222222aa000000,0xaa888888aaaaaaaa],[0x8888888800aa00aa,0xceceeeee,0xffffffff02022222,0xffffffffff0affaa,0xf5005500000000,0xaaa0aa00aaa0aa00,0xfff50000fff50000,0xa00aa00000000,0xa00aa,0xf5005500ff00ff00,0xff00ff000a00aa,0xa0aaaaa0a00aa00,0xaffaaff0a0aaaaa,0xa00aa000a0aaaaa,0xa0faaff0a0aaaaa,0xccccccccffeeeeee],[0x8888888888aaaaaa,0x88aaaaaa88888888,0xaa00aaaa00aa00,0x55005555005500,0x5555555555aa55aa,0xaaaa8888aa888888,0xa0a00000f0a00000,0xeeee0000ffee0000,0xaa55aa55aaaaaaaa,0xcceeeeeecccceeee,0xaa888888aaaa8888,0xffaaff88ff88ff88,0xffffffff00ee00ee,0xee00ee,0xff11ff1100000000,0xeeee000000000000],[0xffeeff00ffeeff00,0xffffffffeeee0000,0x1111ffff00000000,0xff11ff00ff11ff00,0xff00ff00ee00ee,0xffff000011110000,0xff00ff00ffeeffee,0xee00ee00eeeeeeee,0xff22ff22,0xffffffff00220022,0x220022,0xffddffdd00000000,0xff22ff00ff22ff00,0xffffffff22220000,0xddddffff00000000,0xffddff00ffddff00],[0xffffffffdddd0000,0x2222ffff00000000,0xff00ff00220022,0xffff0000dddd0000,0xff00ff00ff22ff22,0xffddffddff00ff00,0x22220000ffff0000,0x22222200222222,0x22002222222222,0x2200220022222222,0x5f5f5f5f0a0a0a0a,0xf5f5f5f5a0a0a0a0,0xeecceecc00000000,0xffffffffeecceecc,0xeecceecc,0x1133113300000000],[0x3333333322002200,0xddffddffcccccccc,0xff55ff55aa00aa00,0x55ff55ff44cc44cc,0xffffffffcceeccee,0xcceeccee,0x3311331100000000,0xcceecccccceecccc,0xffffffff00aa0000,0xff55ffff00000000,0xffddccccffddcccc,0x3333333300220022,0xf0f0f0f000a000a0,0xf0f0f0f000a000a,0xffddffddcccccccc,0xffff00aa00aa00aa],[0xeeffeeffcccccccc,0xaaffaaff88cc88cc,0xaaffaaffaa00aa00,0xffeeffccffeeffcc,0xffffffffeeeecccc,0x1111333300000000,0x3322330033223300,0xf0a0f000f0a0f000,0xf0a0f000f0a0f00,0xffaaff0000000000,0xffffffffffaaff00,0x5500ff00000000,0x3333333322220000,0xf0f0f0f0a0a00000,0xf0f0f0f0a0a0000,0xff00ff00aa0000],[0xff00ff00ffaaff00,0xddddffffcccccccc,0xf5f5fffff0f0f0f0,0xa0a00000f0f0f0f0,0xff55ffffff00ff00,0x5555ffff4444cccc,0x5555ffff5500ff00,0xaaff00ffaaaa0000,0xffddffccffddffcc,0x3311330033113300,0xff55ff0000000000,0xff55ff00,0xff55ff00ff00ff00,0xff00ff00ff55ff00,0xaa88ffccaa88ffcc,0xaaaaffff8888cccc],[0xaaaaffffaa00ff00,0x55ff00ff55550000,0xaa88aa8800000000,0x88aa88aa00000000,0xffccffccaa88aa88,0x33003300220022,0xccffccff88aa88aa,0xf0f00005f5f0000,0xffffff00aaaaaa,0xff00ffaaaaaaaa,0xccffccffcceeccee,0xffffcccceeeecccc,0xffffff00ffaaff00,0x3300330011001100,0x3333000011110000,0x3300330033223322],[0xffffccccddddcccc,0xffffff00ff55ff00,0xaa88aa88,0x33003300bbaabbaa,0x88aa88aa,0xff000000ffaaaaaa,0xffddffddffccffcc,0x5f5f00000f0f0000,0x3311331133003300,0x7755775533003300,0xffffffffaa88aa88,0x22aaaa0022aaaa,0xaa88aaaaaa88aaaa,0xffffffff00330000,0xffccffff00000000,0x220022aaaaaaaa],[0xaaaaaaaa00220022,0xffffffccffccffcc,0xffccffccffcc,0xbbaabbaa00000000,0xbbaabbaa,0xffffffff88aa88aa,0x7755775500000000,0xaaaaaaaa22002200,0x22002200aaaaaaaa,0xccffccffcc00cc00,0xbb00aa00bb00aa,0xbbbbaaaa00000000,0xbbbbaaaa,0xff88ffaaff88ffaa,0xaa22aa00aa22aa00,0xff33ff0000000000],[0xaaaaaaaa22220000,0xff00ff00330000,0xff00ff00ff33ff00,0x22220000aaaaaaaa,0xffccffffff00ff00,0xaaaa000088880000,0x5555000077770000,0xffffffffffcccccc,0xffffff00cccccc,0xaaaaaaaabbaabbaa,0xaa00aa00aa22aa22,0xffffff00ffccff00,0xbbbb0000aaaa0000,0xcc000000ff0000,0xffffffffa0a0aaaa,0xffaaaaaa00000000],[0xffaaaaaa,0xcceeeeeecceeeeee,0xffffffff00aaaaaa,0xff55555500000000,0xaa888888aa888888,0xffcccccc00000000,0xffcccccc,0xaa000000aaaaaaaa,0xccffffffcccccccc,0xaa00aaaaaaaaaaaa,0xccffcccccccccccc,0xaaaaaaaaaa00aaaa,0xccccccccccffcccc,0xaa88aa8888888888,0xffffccccffcccccc,0xa0a0a0a0f0a0f0a0],[0xeeeeeeeeffeeffee,0x4444444455445544,0x3333222222222222,0xff00aa00aa00aa,0xff00ffaaffaaffaa,0xff00cc00cc00cc,0xaaaaaa00aa00aa00,0x3333330033003300,0xaa00aa00aaaaaa00,0x3300330033333300,0x1111000011110000,0x2200220022002200,0xdddd0000dddd0000,0x55000000550000,0x5555000000000000,0x55550000]]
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
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x6a6a6a6a6a6a6a6a
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,8,32,64]
def s1_QM:List Nat:=[1,4,16,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 15 4 4 16 0x1111 0xffff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x3e3e3e3e3e3e3e3e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,16,32]
def s2_QM:List Nat:=[1,64,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 0x1249 0x7fff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0x6e6e6e6e6e6e6e6e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,32,64]
def s3_QM:List Nat:=[1,16,0x80]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 8 0x1249 0x7fff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x3cec3cec3cec3cec
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s4_B s1_B s1_L (by decide+kernel)
theorem s4_s_1:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s4_B s2_B s2_L (by decide+kernel)
theorem s4_s_2:SliceProp true s4_R s4_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s4_B s3_B s3_L (by decide+kernel)
theorem s4_s_3:SliceProp true s4_R s4_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s4_s_0
 · exact s4_s_1
 · exact s4_s_2
 · exact s4_s_3
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s4_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65539,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [15]
set_option maxHeartbeats 0 in
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s4h 6 7 [0x1392]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T:Nat:=0x2828282828282828
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s5_B s0_B s0_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[8,32]
def s5_QM:List Nat:=[1,2,4,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 63 2 6 64 65 0xfff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x2e2e2e2e2e2e2e2e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
def s6_Z:List SliceD:=[]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,32]
def s6_QM:List Nat:=[1,16,64,0x80]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 0x1111 0xffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 3 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T:Nat:=0x2eea2eea2eea2eea
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s7_B s2_B s2_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s7_B s6_B s6_L (by decide+kernel)
theorem s7_s_3:SliceProp true s7_R s7_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s7_B s6_B s6_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
 · exact s7_s_3
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s7_QM:List Nat:=[1,4,16,0x100,0x1000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (1,2)) else (0,1))
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_4:=s7s 1 [0x5c1f]
set_option maxHeartbeats 0 in
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s7h 1 7 [1]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide+kernel)
def s7_x_4:=toC256 s7_d_4
set_option maxHeartbeats 0 in
theorem s7_n_4:1=s7_d_4.length:=rfl
def s7_d_5:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nl:=1) (nx:=s7_x_4) (s7h 6 7 [0x17ac]) s7_cfg s7_l_4 s7_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T:Nat:=0x2ee02ee02ee02ee0
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s8_B s6_B s6_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s8_B s6_B s6_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[32,64,0x80,0x200,0x400,0x800,0x2000]
def s8_QM:List Nat:=[1,2,4,8,16,0x100,0x1000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 3 3 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (0,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_4:=s8s 1 [0x5c1f]
set_option maxHeartbeats 0 in
theorem s8_l_4:LevelN true s8_T 4 s8_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s8h 1 6 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide+kernel)
def s8_x_4:=toC256 s8_d_4
set_option maxHeartbeats 0 in
theorem s8_n_4:1=s8_d_4.length:=rfl
def s8_d_5:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nl:=1) (nx:=s8_x_4) (s8h 4 6 [0xb9]) s8_cfg s8_l_4 s8_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:Nat:=0x2ee0eae02ee0eae0
def s9_R:List Nat:=[0,1,2,3,4]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x8888000088880000,3,[2,3],false):=mkSlice (w:=19) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0x4400440044004400,3,[2,4],false):=mkSlice (w:=10) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0xcc00cc00cc00cc00,4,[0,2,4],false):=mkSlice (w:=10) s9_B s2_B s2_L (by decide+kernel)
theorem s9_s_3:SliceProp true s9_R s9_T (0xf000f000f000f000,3,[0,1,4],false):=mkSlice (w:=12) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_4:SliceProp true s9_R s9_T (0x4444000044440000,3,[2,3],false):=mkSlice (w:=18) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_5:SliceProp true s9_R s9_T (0xf0f00000f0f00000,3,[0,1,3],false):=mkSlice (w:=20) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_6:SliceProp true s9_R s9_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s9_B s1_B s1_L (by decide+kernel)
theorem s9_s_7:SliceProp true s9_R s9_T (0xff000000ff000000,3,[0,1,2],false):=mkSlice (w:=24) s9_B s6_B s6_L (by decide+kernel)
theorem s9_s_8:SliceProp true s9_R s9_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s9_B s8_B s8_L (by decide+kernel)
theorem s9_s_9:SliceProp true s9_R s9_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s9_B s5_B s5_L (by decide+kernel)
theorem s9_s_10:SliceProp true s9_R s9_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s9_B s4_B s4_L (by decide+kernel)
theorem s9_s_11:SliceProp true s9_R s9_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s9_B s7_B s7_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x8888000088880000,3,[2,3],false),(0x4400440044004400,3,[2,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0xf000f000f000f000,3,[0,1,4],false),(0x4444000044440000,3,[2,3],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0x4444444444444444,4,[2,3,4],false),(0xff000000ff000000,3,[0,1,2],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5555000055550000,4,[1,2,3],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
 · exact s9_s_3
 · exact s9_s_4
 · exact s9_s_5
 · exact s9_s_6
 · exact s9_s_7
 · exact s9_s_8
 · exact s9_s_9
 · exact s9_s_10
 · exact s9_s_11
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(8,[(0,2,3)]),(11,[(0,2,3)])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,9,11,13,14,15,21,22,23,25,26,27,29],[0,1,2,3,4,8,10,12,16,17,18,19,20,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000]
def s9_QM:List Nat:=[1,2,4,8,16,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x10000000,0x40000000,0x80000000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 14 14 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (152,9) else (119,9)) else (bif bt v 8 then (46,9) else (38,9))) else (bif bt v 7 then (65543,8) else (66,8))) else (bif bt v 6 then (bif bt v 7 then (64,8) else (54,8)) else (bif bt v 7 then (43,8) else (19,8)))) else (bif bt v 5 then (bif bt v 6 then (65540,7) else (65538,7)) else (bif bt v 6 then (16,7) else (15,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (12,7) else (11,7)) else (bif bt v 6 then (7,7) else (6,7))) else (65539,5))) else (bif bt v 3 then (bif bt v 4 then (10,5) else (8,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (65541,4)) else (bif bt v 3 then (2,4) else (1,4)))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (65536,3)) else (0,2)))
def s9s:=Packed.states g_in5 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 11 [0x1c4a199302dc5d5e1888d793c320bf8babc310bfe00b33405be01753405be00b3340bfe017534071f27864e4bba4c0e3e425e64]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 17 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
def s9_x_3:=toC256 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3:11=s9_d_3.length:=rfl
abbrev s9L4:=LevelN true s9_T 4
theorem s9g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 3 14 14 11 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16 s9_t.perms s9_x_3 Wp hs=true):s9L4 Wp:=levelStep_fast (nl:=11) (nx:=s9_x_3) hs s9_cfg s9_l_3 s9_n_3 rfl h
def s9d4_0:=s9s 40 [0x786cb81c768d81c6212f0e81c7c8981c7cb01b0607189799838ed0979b038c4244bce81c7687b4d83177c8e306442a4ca18a1ee152631886a15266187161ee63,0x2ea69237e580d2323c89a2ffcb01b061c691c3144fc9630afc8e16f804fcd8304bc2ccc618a304bcc625e16653e5804bccabc380983038f91b06071bc33071da,0x2d0c89350e6d1310e6d603605bf2c06cb5810dcd96b00599a4316d60348c0b7c06c0416f80d9810dcb9cb03c32f2c0]
set_option maxHeartbeats 0 in
theorem s9l4_0:s9L4 s9d4_0:=s9g4 (s9h 30 17 [0xc0a61f014e62501f1f07f18143e099]) (by decide+kernel)
def s9d4_1:=s9s 40 [0x864de4f03fcca583c89a2ffc9e1985fc5d49c2fe4164e17fe41fe6ce43a64de42b2471757853e5802ccd218bcb01a460bfe03606290592ed601753491bdac069,0x936d1619342dc2cc9c16e2b24e1816ef0cc41a16e4e0b71b32e07b85b9388d4425e1d390d9bc32f2175786343be447e461e4d237e4f0c646e4164be457e47e45,0x16fc83fcd816e57e4e0b720b2709faf19382dc4fc7bcd8583689b69e07f996d187936d21e]
set_option maxHeartbeats 0 in
theorem s9l4_1:s9L4 s9d4_1:=s9g4 (s9h 11 22 [0x4505c1f1a829c3]) (by decide+kernel)
def s9d4_2:=s9s 26 [0x90ff23862f27863182eaf0c6305fde198621fbc318c5e5238c2357866235b43666c235b4f0d9685d5e18c8dc4fc9616f686ccd816e71e4e0b7e4f0cc16e2ea4e,0x18322bd665183228826c187123226c0f75e92586296192d79c3fc8e2fe1664e0f717f270c8a19934645104b87123225c15]
set_option maxHeartbeats 0 in
theorem s9l4_2:s9L4 s9d4_2:=s9g4 (s9h 11 22 [0x2b9c00da006d003280194700696]) (by decide+kernel)
def s9_d_4:=(s9d4_0++(s9d4_1++s9d4_2))
theorem s9_l_4:s9L4 s9_d_4:=(LA s9l4_0 (LA s9l4_1 s9l4_2))
def s9_x_4:=toC256 s9_d_4
set_option maxHeartbeats 0 in
theorem s9_n_4:106=s9_d_4.length:=by decide+kernel
abbrev s9L5:=LevelN true s9_T 5
theorem s9g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 4 14 14 106 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16 s9_t.perms s9_x_4 Wp hs=true):s9L5 Wp:=levelStep_fast (nl:=106) (nx:=s9_x_4) hs s9_cfg s9_l_4 s9_n_4 rfl h
def s9d5_0:=s9s 40 [0xbc9e1ee15e4f181523026718152166670c51815267181ee1526708f1815266187164718be24f1841ef0ce302a483ccc30e448f70e44ae317bc9e3110c8ebda3e,0x62212e7c181c64e0e3785eb81c65e0e3b44c0e31092e0c0e3c06e0e3b580d81c621380f81c625e5e0e31ed2f071e00973e05785993c2bc5649e302bde19c8342,0x16b00979b442700979d47b5e15d7cc7e4163f4451ed2f5ac03da6d1ed12f2bdac06226cc0]
set_option maxHeartbeats 0 in
theorem s9l5_0:s9L5 s9d5_0:=s9g5 (s9h 85 17 [0xb4a6a5396bbcc7054e2a9829282b8c2b8c00a2a00a12a29894330ee12736187f08ce111e2a18366392025f66bc]) (by decide+kernel)
def s9d5_1:=s9s 40 [0x2e084e07875e5809bcb0174610893c110893ce347f6b01089b4609f93c4fce13cafc7f6b009f9b44fc8449e304bc8e304bcaf704bcaebea3f4471f8cc025e67,0x6b19cb01b4622393c610593f005996c317016c6607867b581e1b6e5ac06dc072a4db5cb01b6d6027d36dac07266c0b7b580d832d6036dac070da0ad603685be,0xc1f1279cc8fce5f01346600b3358628cc]
set_option maxHeartbeats 0 in
theorem s9l5_1:s9L5 s9d5_1:=s9g5 (s9h 102 25 [0xe006a8fe01a23f8019a00c908ec0314018200c5001820fe017abfe2fe0805a802c40112373e01520c640294005280284013a002747f0009500488e0046802258,0x2e417801f200950007a8024401da900f9007a877201e2c014a00ed004e800cd0046803240142bfe2ff831c100e9007287601c200d56f00374b]) (by decide+kernel)
def s9d5_2:=s9s 40 [0xc2123a65d5f71f8848ac95c4246cde1d793c23f217527f24492791bf227f220b27f20ff268bff22772384f05c89fc9e15c5d47e3025c2ccd630e649e12e1665b,0x27862da27da0ff2691cda27da1d326da1d3386db42b24fb43de4d1969e19c836d13ed0c093ed0d9974e3c7f6884c9e1ef689e302dc9c082dc9c16ef0bd702dcb,0x5c0b7b46e0b7e44e0b713f275a0b3]
set_option maxHeartbeats 0 in
theorem s9l5_2:s9L5 s9d5_2:=s9g5 (s9h 109 63 [0x9a8d551d88f54e8cf454e0ed86777d570aab65cca1aa84a64549b8d52699fa9be2b843a2a8b0b4b8e641b2a09b339a7cf682e34530227fb7835a18662405c0b9,0x45c2cd31299ce9]) (by decide+kernel)
def s9d5_3:=s9s 40 [0x8f27dcb4f0cf697e49f6b93c33da1752791bda27dae41fe6de44fa4f43bb44fb48924fb43a64fa6de427e4fb457e4fb44164fb427e3de6d13f27d2785bda786e,0xbc3391d8c7867781fe5730f1fb008fc8d46ccbc306cde19c8d5e1786225bc33a1e8fcb0c7ebfe3fb888a5e21578472155fd2790aafd93ed0d9936d0d9bc36da3,0xf03fc8e31e07f99c672786718626f0ce11e31e19c607b]
set_option maxHeartbeats 0 in
theorem s9l5_3:s9L5 s9d5_3:=s9g5 (s9h 89 99 [0xda7dc9b74865fbe92fbdcfa84345435a0a61531a10d23bb383f6b045318dc2cd4e50171445caf5144d8b756680a2a863526863714af8de9c37aabaaca42d7253,0x27d]) (by decide+kernel)
def s9d5_4:=s9s 40 [0xe89a3f1911e8c88fcb047e703fc9e308e48e3074c9e3a627e4f6071f8628225820ff27821d3278c15923b028fc60f793d80c7e31e05998c63c0b3338628c7863,0x6087f93d8243fc9e3021fe4f0f70ff278c2c127f218127f20b327862f22787bf2278c175278c17f270c17fe46e3130b32787b98993c621f93c621a93c23c3dc9,0x183224f0c50f7258c0f7159338c2c3279]
set_option maxHeartbeats 0 in
theorem s9l5_4:s9L5 s9d5_4:=s9g5 (s9h 94 110 [0x582bbd91f5ef2dddb5daabb5aed51adb41447632cfb7d73bbeb36455d4e4286db4fc2475ee2cc1a3c2ebc6b6fa14d3720bb4585d71f4145ef6f82c27ecbcfde9,0x6e7ce6]) (by decide+kernel)
def s9d5_5:=s9s 3 [0x1861e4f1889a4f183224d]
set_option maxHeartbeats 0 in
theorem s9l5_5:s9L5 s9d5_5:=s9g5 (s9h 10 120 [0x2edd86dcfce5d3]) (by decide+kernel)
def s9_d_5:=((s9d5_0++(s9d5_1++s9d5_2))++(s9d5_3++(s9d5_4++s9d5_5)))
theorem s9_l_5:s9L5 s9_d_5:=(LA (LA s9l5_0 (LA s9l5_1 s9l5_2)) (LA s9l5_3 (LA s9l5_4 s9l5_5)))
def s9_x_5:=toC256 s9_d_5
set_option maxHeartbeats 0 in
theorem s9_n_5:203=s9_d_5.length:=by decide+kernel
abbrev s9L6:=LevelN true s9_T 6
theorem s9g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s9_T 5 14 14 203 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s9_PM s9_QM s9_C16 s9_K16 s9_t.perms s9_x_5 Wp hs=true):s9L6 Wp:=levelStep_fast (nl:=203) (nx:=s9_x_5) hs s9_cfg s9_l_5 s9_n_5 rfl h
def s9d6_0:=s9s 40 [0xe1815e4f0415e4f0af785fb815e5f181524760b1f9c58fc610793c83de17ee10797c2a483cbc7223f20f3c5e702f2171e8cf84f4431ffc285eb413e4dc013e5d,0xc070be0b017f03c2fdcc05fb5809b6b017442701748447f80844be27e3fc027e5f12f1fe012f2f8f68ff00f697f004b974c447d80c44bc1c63e0e3c05]
set_option maxHeartbeats 0 in
theorem s9l6_0:s9L6 s9d6_0:=s9g6 (s9h 260 17 [0x3b86005af8c631983250cc12ce3555e0f79c4a2bcae677dde7199a8dc17795cdbcee724054940d4110db0dbc25309260c0bc25395c3b9222a6f49cc033bcd2bc,0x3095c0a6f99d0fee37c17861ed27d369c3349a83aef85f57c6043490eea0d319714b916b92612e9c5175cc5d70c6634298d548692630e25243064da8322b8ab9,0x12a7fdc9a5590daf816d57d469202b267453b8]) (by decide+kernel)
def s9d6_1:=s9s 40 [0x865a27da384f05689f69e17ee5a2f9c98f82dc7c21270be08424be212f0afc85fc87e12f209e3025c9e3025cbe3e23f27d1f8ad8fd8347f82413c660278cc05f,0x1098fc3dc7f703dcbf71e15cb147f707b4bf7183cbef08649f708649e42a2fb4f09f72d13ce545f6b913ed13e93ed09f93ed1c99382ded13]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s9l6_1:s9L6 s9d6_1:=s9g6 (s9h 356 52 [0x604080be8160bc3892080be82495884ef24e00bca4056402ea01710092805b40807c8039400b4b602ca2596d41016100ae804e4009080474021a00f50074b78,0x1404a4037201952f80de97c01b900928006d4036201ad00d48069403420019d0033201950090a6406445c177bc9240063470401896c24990185003020017d6e4,0x4bfc04c400fc96033239203aa007d4b0195080e8807c403da01e900f28901e13fc792028039a3803b201d5003a200734025a1019d00e480714320382001990b0,0x408c403f2022d0114808655c0504011280221009e808740432007d4203da021501089fe0106b60272049010d000ec804d4033a3f0082400f68081404023f01fd,0x2a21025d081188780442014d004b200524004920239004aa02410128808c4041a024d0043a001450124808a40122840904040a023d0114abef811c808a4011a8,0xa5747ef0baf60bffcaf808050210917c900f1004fa041a0bc027900ac16023c409e4013ab604e23fe02aa01b9004b258112bfe04da0269004ca009047fffe0,0xf0878051224e4f02ebd8ff0285]) (by decide+kernel)
def s9d6_2:=s9s 34 [0x147e303dcbe1fe3f19c8be30e13c8e47e3a63f1d3385f18089e08e13c5647e083dcbe3de3f0427e5f18f08e31e15c8347e3023f1b31f8d9bc2fa25bc2f82b85f,0x397178c181278c0b3278628c278c0f72787f8bc607f93c672278c313278478c278c1812f8598fc3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s9l6_2:s9L6 s9d6_2:=s9g6 (s9h 403 163 [0x4e61059faf6ed7c62a9c0dc15f4c252fc47037c229c96504d82cdd0f487bf04e0ace4f1668bf488bf582f16eacc49cc55ba09856e9218d4ad757f0ce38b2e08f,0x3626ce09b357dee0a4f382a49cc7047bbd2666ef322bbd256819274975a1f92c9b6128b0bcfd4b4d4ebbdc178b3f0d38e37d9f1b494bf383cc2f78b2fb30db40,0x1d33316c9c364717e3bb3037a623dc04d260df8dc2f8c6ef054df9c5ee78f0b8b7db8b75e9417e09c1e637bc985076fb4e1ce9dde0fd8b9151d4be8f74904c5c,0x12713ea8d0be2f7dfba5edf92d1b9c9e637bc90451a128cc827ba53de88325ddf8f59a2610fece2fb4595c7bd9e5cdfea90dde24d0f7a7447b8c67d04c5c360a,0x7dd166e5714bdbf3ba4f3]) (by decide+kernel)
def s9_d_6:=(s9d6_0++(s9d6_1++s9d6_2))
theorem s9_l_6:s9L6 s9_d_6:=(LA s9l6_0 (LA s9l6_1 s9l6_2))
def s9_x_6:=toC256 s9_d_6
set_option maxHeartbeats 0 in
theorem s9_n_6:114=s9_d_6.length:=by decide+kernel
def s9_d_7:=s9s 23 [0x1205e305e307e707e087ef07f707e4322fb42fb43f1091f84b8ff00fc2bc7f107e2163f0a91f9078fcf0ffe0fca0fc27c7e1063f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s9_l_7:LevelN true s9_T 7 s9_d_7:=levelStep_fast (nl:=114) (nx:=s9_x_6) (s9h 381 17 [0x8d64972dacb4179265c9838b92d5dbbc331313385131331c63bc112fa6f430c0cc38979df579b78ab5c0cc60c570af31bb88dc0710a6070c83e737735e60d0bc,0x9b4449302098d47121cfdc2228ba92d04fa6127f39d1e3fd10708326309c9931275be1c836703ea666fbc117db0f4cc661c372da0cb6a6b4cc264b45b86cb3e1,0x52682ad25ce92f2bca2b7c726d43161b3dc467028826289c8e2e93da4f49a0cf4cb1d6e8badd9795cc1951354421a6f6c6a1d17e2684ad316e398b578adaea18,0x13f8fbbc91e9b9bb733a199b7dce7481bb36d69dbdc7bbc65a5923bab49ee312db84da26db0ddbe2e7676b7de7745e64506]) s9_cfg s9_l_6 s9_n_6 rfl (by decide+kernel)
def s9_x_7:=toC256 s9_d_7
set_option maxHeartbeats 0 in
theorem s9_n_7:23=s9_d_7.length:=rfl
def s9_d_8:=s9s 1 [31]
set_option maxHeartbeats 0 in
theorem s9_l_8:LevelN true s9_T 8 s9_d_8:=levelStep_fast (nl:=23) (nx:=s9_x_7) (s9h 24 17 [0x33131c61304c4db9ca999a2e]) s9_cfg s9_l_7 s9_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T:Nat:=0x1a1a1a1a1a1a1a1a
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s10_B s0_B s0_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,16]
def s10_QM:List Nat:=[1,4,32,64,0x80]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 31 3 5 32 0x421 0x7fff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [7]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 4 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0x2c2c2c2c2c2c2c2c
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s11_B s0_B s0_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,32]
def s11_QM:List Nat:=[1,2,16,64,0x80]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 31 3 5 32 0x421 0x7fff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in3 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [7]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 4 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0xacacacacacacacac
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,32,0x80]
def s12_QM:List Nat:=[1,2,16,64]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 0x1111 0xffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in3 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_2:=s12s 1 [7]
set_option maxHeartbeats 0 in
theorem s12_l_2:LevelN true s12_T 2 s12_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 3 [0]) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T:Nat:=0x1aca1aca1aca1aca
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x5050505050505050,3,[1,3],false):=mkSlice (w:=4) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0x3300330033003300,3,[0,2],false):=mkSlice (w:=8) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0x3333333333333333,4,[3,0,2],false):=mkSlice (w:=0) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0xff00ff00ff00ff,3,[1,0,2],false):=mkSlice (w:=0) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s13_B s6_B s6_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x5050505050505050,3,[1,3],false),(0x3300330033003300,3,[0,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,4,[3,0,2],false),(0xff00ff00ff00ff,3,[1,0,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
 · exact s13_s_4
 · exact s13_s_5
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[1,3,6,7,9,11,12],[0,2,4,5,8,10,13,14,15])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x1000]
def s13_QM:List Nat:=[1,4,16,32,0x100,0x400,0x2000,0x4000,0x8000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 6 6 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (bif bt v 2 then (65539,3) else (65538,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 2 [0x7cdc276113152d]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 9 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide+kernel)
def s13_x_4:=toC256 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4:2=s13_d_4.length:=rfl
def s13_d_5:=s13s 8 [0xc717b82f707cc5474c547f00e8858fa01f]
set_option maxHeartbeats 0 in
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nl:=2) (nx:=s13_x_4) (s13h 15 9 [0xa20de222c0313e4]) s13_cfg s13_l_4 s13_n_4 rfl (by decide+kernel)
def s13_x_5:=toC256 s13_d_5
set_option maxHeartbeats 0 in
theorem s13_n_5:8=s13_d_5.length:=rfl
def s13_d_6:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_6:LevelN true s13_T 6 s13_d_6:=levelStep_fast (nl:=8) (nx:=s13_x_5) (s13h 10 9 [0xdce7a6]) s13_cfg s13_l_5 s13_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T:Nat:=0xab80ab80ab80ab8
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s14_B s11_B s11_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s14_B s12_B s12_L (by decide+kernel)
def s14_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[8,16,32,0x80,0x200,0x800]
def s14_QM:List Nat:=[1,2,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (1,2)))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 2 [0xb06392961132c]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 6 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
def s14_x_3:=toC256 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3:2=s14_d_3.length:=rfl
def s14_d_4:=s14s 3 [0x638f90d8f961d]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=2) (nx:=s14_x_3) (s14h 5 6 [0x1762]) s14_cfg s14_l_3 s14_n_3 rfl (by decide+kernel)
def s14_x_4:=toC256 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:3=s14_d_4.length:=rfl
def s14_d_5:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nl:=3) (nx:=s14_x_4) (s14h 3 6 [50]) s14_cfg s14_l_4 s14_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T:Nat:=0x3ee03ee03ee03ee
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s15_B s2_B s2_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,4,8,32,64,0x80,0x100,0x200]
def s15_QM:List Nat:=[1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T:Nat:=0xeee2eee2eee2eee2
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s16_B s12_B s12_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s16_QM:List Nat:=[1,4,8,16,0x100,0x1000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0x88ba88ba88ba88ba
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
def s17_Z:List SliceD:=[]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=fun _ h=>by cases h
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide+kernel)
def s17_PM:List Nat:=[2,8,16,32,0x80,0x800,0x8000]
def s17_QM:List Nat:=[1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 3 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0xaaacaaacaaacaaac
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s18_B s12_B s12_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def s18_QM:List Nat:=[1,2,16,64,0x100,0x400,0x1000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0xefe0efe0efe0efe
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s19_B s6_B s6_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s19_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [15]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 4 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:Nat:=0x3ccfad803ccfad8
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s20_B s10_B s10_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0x1100110011001100,3,[2,4],false):=mkSlice (w:=8) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xff000000ff,3,[1,2,0],false):=mkSlice (w:=0) s20_B s12_B s12_L (by decide+kernel)
theorem s20_s_4:SliceProp true s20_R s20_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s20_B s2_B s2_L (by decide+kernel)
theorem s20_s_5:SliceProp true s20_R s20_T (0x5500550055005500,4,[2,1,4],false):=mkSlice (w:=8) s20_B s10_B s10_L (by decide+kernel)
theorem s20_s_6:SliceProp true s20_R s20_T (0x333300003333,3,[3,2,0],false):=mkSlice (w:=0) s20_B s12_B s12_L (by decide+kernel)
theorem s20_s_7:SliceProp true s20_R s20_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s20_B s3_B s3_L (by decide+kernel)
theorem s20_s_8:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,5,[0,2,1,4],false):=mkSlice (w:=8) s20_B s15_B s15_L (by decide+kernel)
theorem s20_s_9:SliceProp true s20_R s20_T (0x3333333333333333,6,[3,0,2,4],false):=mkSlice (w:=0) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_10:SliceProp true s20_R s20_T (0x5555555555555555,7,[2,1,4,3],false):=mkSlice (w:=0) s20_B s13_B s13_L (by decide+kernel)
theorem s20_s_11:SliceProp true s20_R s20_T (0xc0c0c0c0c0c0c0c,3,[0,4,3],false):=mkSlice (w:=2) s20_B s6_B s6_L (by decide+kernel)
theorem s20_s_12:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false):=mkSlice (w:=0) s20_B s8_B s8_L (by decide+kernel)
theorem s20_s_13:SliceProp true s20_R s20_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s20_B s6_B s6_L (by decide+kernel)
theorem s20_s_14:SliceProp true s20_R s20_T (0xffff0000ffff,4,[2,0,1,3],false):=mkSlice (w:=0) s20_B s16_B s16_L (by decide+kernel)
theorem s20_s_15:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true):=mkSlice (w:=4) s20_B s17_B s17_L (by decide+kernel)
theorem s20_s_16:SliceProp true s20_R s20_T (0x4444444444444444,3,[2,4,3],false):=mkSlice (w:=2) s20_B s6_B s6_L (by decide+kernel)
theorem s20_s_17:SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[1,2,0,4],false):=mkSlice (w:=0) s20_B s18_B s18_L (by decide+kernel)
theorem s20_s_18:SliceProp true s20_R s20_T (0xcccccccccccccccc,4,[0,2,4,3],false):=mkSlice (w:=2) s20_B s19_B s19_L (by decide+kernel)
theorem s20_s_19:SliceProp true s20_R s20_T (0x55005500550055,3,[1,2,4],false):=mkSlice (w:=0) s20_B s12_B s12_L (by decide+kernel)
theorem s20_s_20:SliceProp true s20_R s20_T (0xf000f000f000f00,3,[0,4,1],false):=mkSlice (w:=8) s20_B s6_B s6_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x505000005050000,3,[1,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0x1100110011001100,3,[2,4],false),(0xff000000ff,3,[1,2,0],false),(0x3300330033003300,4,[0,2,4],false),(0x5500550055005500,4,[2,1,4],false),(0x333300003333,3,[3,2,0],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xff00ff00ff00ff00,5,[0,2,1,4],false),(0x3333333333333333,6,[3,0,2,4],false),(0x5555555555555555,7,[2,1,4,3],false),(0xc0c0c0c0c0c0c0c,3,[0,4,3],false),(0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0xffff0000ffff,4,[2,0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[4,3,0,1],true),(0x4444444444444444,3,[2,4,3],false),(0xff00ff00ff00ff,4,[1,2,0,4],false),(0xcccccccccccccccc,4,[0,2,4,3],false),(0x55005500550055,3,[1,2,4],false),(0xf000f000f000f00,3,[0,4,1],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
 · exact s20_s_4
 · exact s20_s_5
 · exact s20_s_6
 · exact s20_s_7
 · exact s20_s_8
 · exact s20_s_9
 · exact s20_s_10
 · exact s20_s_11
 · exact s20_s_12
 · exact s20_s_13
 · exact s20_s_14
 · exact s20_s_15
 · exact s20_s_16
 · exact s20_s_17
 · exact s20_s_18
 · exact s20_s_19
 · exact s20_s_20
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[(0,2,3)]),(11,[]),(12,[]),(9,[(1,1,3)]),(13,[]),(14,[]),(10,[(1,0,1)]),(10,[(3,0,3)]),(10,[(3,1,2)]),(10,[]),(15,[]),(9,[(1,2,3)]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(10,[(0,2,3),(1,4,1)]),(9,[(1,1,3),(0,4,0)])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[3,4,6,7,9,11,12,13,14,15,18,19,22,23,24,25],[0,1,2,5,8,10,16,17,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s20_QM:List Nat:=[1,2,4,32,0x100,0x400,0x10000,0x20000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 29 29 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (65536,9) else (66,9)) else (34,8)) else (bif bt v 7 then (15,8) else (10,8))) else (bif bt v 6 then (65538,7) else (32,7))) else (bif bt v 5 then (bif bt v 6 then (27,7) else (23,7)) else (bif bt v 6 then (17,7) else (16,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (13,7) else (12,7)) else (65540,6)) else (bif bt v 5 then (65539,6) else (14,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (9,6) else (6,6)) else (65544,5)) else (65542,4))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (65537,4)) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [0x317182ba64]
set_option maxHeartbeats 0 in
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 32 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide+kernel)
def s20_x_3:=toC256 s20_d_3
set_option maxHeartbeats 0 in
theorem s20_n_3:1=s20_d_3.length:=rfl
def s20_d_4:=s20s 9 [0xfc3057514509f860aea27a13f0c15dc884fc62e30cc62e2ba5cfc1f62ba6cfc5860aea13f13f93bf161816284]
set_option maxHeartbeats 0 in
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nl:=1) (nx:=s20_x_3) (s20h 6 32 [0x3f3d3a9]) s20_cfg s20_l_3 s20_n_3 rfl (by decide+kernel)
def s20_x_4:=toC256 s20_d_4
set_option maxHeartbeats 0 in
theorem s20_n_4:9=s20_d_4.length:=rfl
def s20_d_5:=s20s 35 [0x9f8575144f9f984c574f9f857513cf9f860ae9bbf0c453367e1990cdf857721f3f18b97bf07d93bf162c73b7e2c30cdf8b0ae9f3f0c0b1377e1b5277e2c1627c,0xf8fcb0c0b13a9611d2a876960b13cfe4572c9397e4572d7e4552c73b16396495bf22a97bf16596bf0c2c9337e0c5186efc47e5efc47a4efc30574d9f9854574f,0x1da47e5b2c8b65e4591f961932b93]
set_option maxHeartbeats 0 in
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nl:=9) (nx:=s20_x_4) (s20h 87 32 [0x1f49f03127914dd6ae46b4972a720d1d53d4d2783d60d7f26720d0892d068e84b68ca76fe18fad64f85f0a9]) s20_cfg s20_l_4 s20_n_4 rfl (by decide+kernel)
def s20_x_5:=toC256 s20_d_5
set_option maxHeartbeats 0 in
theorem s20_n_5:35=s20_d_5.length:=rfl
abbrev s20L6:=LevelN true s20_T 6
theorem s20g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s20_T 5 29 29 35 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s20_PM s20_QM s20_C16 s20_K16 s20_t.perms s20_x_5 Wp hs=true):s20L6 Wp:=levelStep_fast (nl:=35) (nx:=s20_x_5) hs s20_cfg s20_l_5 s20_n_5 rfl h
def s20d6_0:=s20s 40 [0x74be1da1625b2c1625dfc59256fc5925efc58e56fc58e5efd60bdfa413bf0c277e185efcf0bdf886cbdf8574b9f8574bdf914cb9fb317bf642f7e2c5efc1625e,0x7cc7e63a3f31b1f18de62f0ea8fc6642b876e42f9408fc3ec7e58615cb1c2f876962f9ce8fcb662e8c0b12f9cd8fc6d47e16236a5f3191f88e8fc2c44]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s20l6_0:s20L6 s20d6_0:=s20g6 (s20h 381 32 [0xb99132b0417705209dd4aef3cdc4a5afb46cef69d84ff3905dcb901594af9283d56b9c2d7d1e504a83c208845142f8420508a28bd93c9431f52293c2dce0f52,0x4709f1182f91440398595995e1adf7bf87eb91068ae470e8ae4f0fe709087680c1be2105ed894cb54b64283a81f8f5b548b417420bb8290e9de0c9a950888ee1,0x843af0815c246c6d8a4c77a67e41eb9012d91c830605722210709110782bc0d98428217c4d3a713b83282955f6f8f]) (by decide+kernel)
def s20d6_1:=s20s 18 [0x1658ecb2c7ec2e3e0c11e8608fc3147e18a30be1723f08f1f0478c2f22d8f864c7e63e3f0ed785b20d1f8c08fc8fc7e47a3f]
set_option maxHeartbeats 0 in
theorem s20l6_1:s20L6 s20d6_1:=s20g6 (s20h 130 49 [0x201affe20820267223be22f052795f07ee70983013f3b82e380cfeea73b0107fe498300fffe1be5c347be099c217f949ccbb9e217710477f8682326565c832d1,2]) (by decide+kernel)
def s20_d_6:=(s20d6_0++s20d6_1)
theorem s20_l_6:s20L6 s20_d_6:=(LA s20l6_0 s20l6_1)
def s20_x_6:=toC256 s20_d_6
set_option maxHeartbeats 0 in
theorem s20_n_6:58=s20_d_6.length:=by decide+kernel
def s20_d_7:=s20s 14 [0xb03f903f0d71f8c1f9c1f8768fde0fc86c7f987f787f907e587e1623ffc3e]
set_option maxHeartbeats 0 in
theorem s20_l_7:LevelN true s20_T 7 s20_d_7:=levelStep_fast (nl:=58) (nx:=s20_x_6) (s20h 239 32 [0x6864b397e080e26e01ce6eb7191a43884122b6fcdb43b5471818b251b94a0ea5fc16b42258b1d41634c1d0b0aad78abbfa6eab907ce991a35ad6b5ac514580f5,0x33bcde585f2289b8ad17040ca1848c17b0260c4e6a0fb8b0be40d923ec174b984726a151d59cbd206d0cd192b390dc838877e2336e6045239ca4fc8286bd5599,0x4b4cef17e564135970ab]) s20_cfg s20_l_6 s20_n_6 rfl (by decide+kernel)
def s20_x_7:=toC256 s20_d_7
set_option maxHeartbeats 0 in
theorem s20_n_7:14=s20_d_7.length:=rfl
def s20_d_8:=s20s 1 [31]
set_option maxHeartbeats 0 in
theorem s20_l_8:LevelN true s20_T 8 s20_d_8:=levelStep_fast (nl:=14) (nx:=s20_x_7) (s20h 13 32 [0xb5ad62d65fab759d]) s20_cfg s20_l_7 s20_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T:Nat:=0x2efa2efa2efa2efa
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s21_B s6_B s6_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def s21_QM:List Nat:=[1,4,0x100,0x1000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (bif bt v 1 then (65537,2) else (1,2)))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 2 [0x5c109256191092c]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 6 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
def s21_x_3:=toC256 s21_d_3
set_option maxHeartbeats 0 in
theorem s21_n_3:2=s21_d_3.length:=rfl
def s21_d_4:=s21s 3 [0x1e0fdc1f1091d]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=2) (nx:=s21_x_3) (s21h 3 6 [19]) s21_cfg s21_l_3 s21_n_3 rfl (by decide+kernel)
def s21_x_4:=toC256 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4:3=s21_d_4.length:=rfl
def s21_d_5:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=3) (nx:=s21_x_4) (s21h 3 6 [35]) s21_cfg s21_l_4 s21_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T:Nat:=0x88b888b888b888b8
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s22_B s6_B s6_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s22_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T:Nat:=0x8f808f808f808f8
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s23_B s6_B s6_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[8,16,32,64,0x80,0x800]
def s23_QM:List Nat:=[1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 4 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T:Nat:=0x8f8fbc808f8fbc8
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x1010101010101010,3,[3,4],false):=mkSlice (w:=4) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s24_B s6_B s6_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xf000f000f000f00,3,[4,1,0],true):=mkSlice (w:=8) s24_B s6_B s6_L (by decide+kernel)
theorem s24_s_3:SliceProp true s24_R s24_T (0xcccc0000cccc0000,3,[0,2,3],false):=mkSlice (w:=18) s24_B s6_B s6_L (by decide+kernel)
theorem s24_s_4:SliceProp true s24_R s24_T (0xf0f00000f0f,3,[0,3,1],false):=mkSlice (w:=0) s24_B s12_B s12_L (by decide+kernel)
theorem s24_s_5:SliceProp true s24_R s24_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_6:SliceProp true s24_R s24_T (0x555500005555,3,[2,3,1],false):=mkSlice (w:=0) s24_B s12_B s12_L (by decide+kernel)
theorem s24_s_7:SliceProp true s24_R s24_T (0xaaaa0000aaaa0000,3,[1,2,3],false):=mkSlice (w:=17) s24_B s6_B s6_L (by decide+kernel)
theorem s24_s_8:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s24_B s22_B s22_L (by decide+kernel)
theorem s24_s_9:SliceProp true s24_R s24_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s24_B s23_B s23_L (by decide+kernel)
theorem s24_s_10:SliceProp true s24_R s24_T (0xffff0000ffff,4,[3,1,0,2],false):=mkSlice (w:=0) s24_B s16_B s16_L (by decide+kernel)
theorem s24_s_11:SliceProp true s24_R s24_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s24_B s11_B s11_L (by decide+kernel)
theorem s24_s_12:SliceProp true s24_R s24_T (0x5555555555555555,6,[2,1,3,4],false):=mkSlice (w:=0) s24_B s14_B s14_L (by decide+kernel)
theorem s24_s_13:SliceProp true s24_R s24_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s24_B s2_B s2_L (by decide+kernel)
theorem s24_s_14:SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s24_B s21_B s21_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x1010101010101010,3,[3,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xf000f000f000f00,3,[4,1,0],true),(0xcccc0000cccc0000,3,[0,2,3],false),(0xf0f00000f0f,3,[0,3,1],false),(0x2020202020202020,3,[3,4],false),(0x555500005555,3,[2,3,1],false),(0xaaaa0000aaaa0000,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xffff0000ffff,4,[3,1,0,2],false),(0x2222222222222222,4,[2,3,4],false),(0x5555555555555555,6,[2,1,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
 · exact s24_s_3
 · exact s24_s_4
 · exact s24_s_5
 · exact s24_s_6
 · exact s24_s_7
 · exact s24_s_8
 · exact s24_s_9
 · exact s24_s_10
 · exact s24_s_11
 · exact s24_s_12
 · exact s24_s_13
 · exact s24_s_14
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(12,[(1,1,3)]),(14,[(0,1,3)]),(14,[(0,2,3)]),(12,[(2,2,3)]),(12,[(1,2,3)]),(14,[(3,2,3)]),(12,[(1,1,3),(0,4,0)]),(14,[(0,1,3),(1,4,0)]),(14,[(0,1,3),(0,2,3)]),(12,[(2,2,3),(1,1,3)])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,19,20,21,22,23,27],[0,1,2,4,5,10,16,17,18,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[8,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000]
def s24_QM:List Nat:=[1,2,4,16,32,0x400,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 25 25 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (290,10) else (278,10)) else (bif bt v 9 then (264,10) else (215,10))) else (bif bt v 8 then (bif bt v 9 then (211,10) else (192,10)) else (bif bt v 9 then (179,10) else (178,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (158,10) else (141,10)) else (bif bt v 9 then (137,10) else (134,10))) else (bif bt v 8 then (bif bt v 9 then (126,10) else (121,10)) else (bif bt v 9 then (118,10) else (117,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (116,10) else (111,10)) else (bif bt v 9 then (83,10) else (71,10))) else (bif bt v 8 then (bif bt v 9 then (55,10) else (52,10)) else (bif bt v 9 then (38,10) else (35,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (34,10) else (30,10)) else (bif bt v 9 then (25,10) else (24,10))) else (bif bt v 8 then (bif bt v 9 then (23,10) else (22,10)) else (319,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (283,9) else (281,9)) else (bif bt v 8 then (280,9) else (184,9))) else (bif bt v 7 then (bif bt v 8 then (183,9) else (170,9)) else (bif bt v 8 then (97,9) else (81,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (57,9) else (37,9)) else (bif bt v 8 then (36,9) else (33,9))) else (bif bt v 7 then (bif bt v 8 then (32,9) else (31,9)) else (bif bt v 8 then (29,9) else (3,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (21,8) else (20,8)) else (bif bt v 7 then (19,8) else (18,8))) else (bif bt v 6 then (bif bt v 7 then (17,8) else (16,8)) else (bif bt v 7 then (15,8) else (11,8)))) else (bif bt v 5 then (bif bt v 6 then (65540,7) else (12,7)) else (bif bt v 6 then (5,7) else (4,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65543,6) else (65538,6)) else (bif bt v 5 then (14,6) else (13,6))) else (bif bt v 4 then (bif bt v 5 then (10,6) else (9,6)) else (bif bt v 5 then (8,6) else (6,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65544,5) else (65541,5)) else (bif bt v 4 then (65539,5) else (7,5))) else (bif bt v 3 then (65542,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65536,4) else (2,4)) else (1,3)) else (0,2)))
def s24s:=Packed.states g_in5 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_2:=s24s 2 [0x1850a1b6600d92839060]
set_option maxHeartbeats 0 in
theorem s24_l_2:LevelN true s24_T 2 s24_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 28 [0]) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide+kernel)
def s24_x_2:=toC256 s24_d_2
set_option maxHeartbeats 0 in
theorem s24_n_2:2=s24_d_2.length:=rfl
def s24_d_3:=s24s 11 [0x19f0a14c41720836cd03aa0836cd030106de44014286d96020ca0e4192f06c8db9a2f12082345e0d9159345e0d9b921001b250658]
set_option maxHeartbeats 0 in
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nl:=2) (nx:=s24_x_2) (s24h 4 28 [0x2a351]) s24_cfg s24_l_2 s24_n_2 rfl (by decide+kernel)
def s24_x_3:=toC256 s24_d_3
set_option maxHeartbeats 0 in
theorem s24_n_3:11=s24_d_3.length:=rfl
abbrev s24L4:=LevelN true s24_T 4
theorem s24g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s24_T 3 25 25 11 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s24_PM s24_QM s24_C16 s24_K16 s24_t.perms s24_x_3 Wp hs=true):s24L4 Wp:=levelStep_fast (nl:=11) (nx:=s24_x_3) hs s24_cfg s24_l_3 s24_n_3 rfl h
def s24d4_0:=s24s 40 [0x646dcb41b24865a0b90d92e06c82906a0d91592d06cdc90720d70d9b872b8c365a0f90d9b878bc1b320d978606c9b2f120972f06c8649e2f06c82345e0d9b878,0xb7083365e0830b3365e2410c93c5e23b083365e0c90410688bc1062b26cbd7020e421020ca0cb978c84b97811cf9b0904324b4c3a2025a0d92cd2d06c9229703,0x4610c92d31388096891c304b848e1665a6251f3118f98847cc3e3e188be4e45d904e0f93212e5e1]
set_option maxHeartbeats 0 in
theorem s24l4_0:s24L4 s24d4_0:=s24g4 (s24h 25 28 [0x63d347a3d9f27c3c51b8f4d9f87c3c534788209f53]) (by decide+kernel)
def s24d4_1:=s24s 40 [0x80dbc960e83036f21d0106de43c06d880e43c319e42e3188f98bc7cc5a3e62b1f0c46327020c109f36167c8270c2cf27065967972e06084f9d18a47c1f27425c,0x164417c2852d023232d19188096891436cb836e1b65a2430db2d06d9689702e436cb80836e41a86020db35065820db3c120822d0ea86d972f0c0db365e041b66,0xf96352e7c043e66a467904e188ca4e1d5f808d57811d19aaf065fc048819f0]
set_option maxHeartbeats 0 in
theorem s24l4_1:s24L4 s24d4_1:=s24g4 (s24h 23 34 [0x29e8f17e5f1e7f367e62f8a3e9e099a3c5f1cc73]) (by decide+kernel)
def s24d4_2:=s24s 38 [0x3af1e0b335169c8270c2d32716986496b21e0b33931f8f8404e94b418242e5c2170b32d31e8f98ec7cc723e6371f7c041826a0b9f808d419648208f01964825c,0x425cd28da0897791ac9b7825c2ccd212e18e3ea712c43a12e7115b1b7298ad86095456c2cca61722b6556491f3238f99147cc863e0cb4612e07cb209711a641,0x141c8238c2852394390e91c84c7d48e083]
set_option maxHeartbeats 0 in
theorem s24l4_2:s24L4 s24d4_2:=s24g4 (s24h 10 31 [0x27cbf9a609e6cf1]) (by decide+kernel)
def s24_d_4:=(s24d4_0++(s24d4_1++s24d4_2))
theorem s24_l_4:s24L4 s24_d_4:=(LA s24l4_0 (LA s24l4_1 s24l4_2))
def s24_x_4:=toC256 s24_d_4
set_option maxHeartbeats 0 in
theorem s24_n_4:118=s24_d_4.length:=by decide+kernel
abbrev s24L5:=LevelN true s24_T 5
theorem s24g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s24_T 4 25 25 118 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s24_PM s24_QM s24_C16 s24_K16 s24_t.perms s24_x_4 Wp hs=true):s24L5 Wp:=levelStep_fast (nl:=118) (nx:=s24_x_4) hs s24_cfg s24_l_4 s24_n_4 rfl h
def s24d5_0:=s24s 40 [0x8bc1921067cbc1062626cbc0820cd97ae0419f2f1cf97032420cb473e3e1010832d3268f992c7c1b360bc1b320bc1ae1b25e181b25e0d9045a0d9b85abc1b25c,0x831592f0658419711747c10618f20ecca23eb810720ec1af7020cec1f21065c0f9b81067c3211f190dc2f3278faf041c8365e181066cbc10664a78bc1921067,0x2430832f0418599782e420cb83020c4c4dc4761065e45f1f02083906e]
set_option maxHeartbeats 0 in
theorem s24l5_0:s24L5 s24d5_0:=s24g5 (s24h 131 28 [0x1cff3e5bcf119a1d927a1606c11278f16c4afa27c40d5f09f67d1e020c20d436c3c4fa1a652444c20d824d82cdd36b3c9fda7a78fe80843c13e898b347bd0531,0x1491d7d310c49939606b34582720d76cbf507389e71dacfa7b]) (by decide+kernel)
def s24d5_1:=s24s 40 [0x835ee04f9d827c84cbc1ee13e5e0f909f2e07cdc09f3e1d08f8e86e17832427cb420213e5a247b05e247905e0d72472f0c2472f16684197891420cb836e1065e,0x24309f2f04f859978604f8989b88ec27cbc8c63e0413f20dc30104f9b827c564bc19613e5c0cb0413e7c2cf1f167822f04f863c83b10e84f97994c7d7027e41d,0xd70db2f0c0db2f020db2d5e0db2e06de42e16684f9786dc27cbc18213e5c]
set_option maxHeartbeats 0 in
theorem s24l5_1:s24L5 s24d5_1:=s24g5 (s24h 82 62 [0x749acdb7c7a2373768f4104331e998f7310da3b4c6acd2cc71a20d61598b452f916853e6ff6dcdf101012a353bd27239c27293669491]) (by decide+kernel)
def s24d5_2:=s24s 40 [0x66357c1f32f2338f8757e17af0cf86e4651f7c0c92d5ef808d5f32583b0cf990edf01643d1918f8c8f217be08096be080e43d1619f0eccaa3e0dbb05e0db905e,0x836e5af81825ef84865af85a25e0b9f85e65b1f7c0520d433e0235023a32d7c043de780cbf808f0197f011e8e8c7c197f0b8cb23e6571f07cfc2e7ccd20ddf01,0x1ae42e5e1842e5ef848a5ef]
set_option maxHeartbeats 0 in
theorem s24l5_2:s24L5 s24d5_2:=s24g5 (s24h 140 95 [0x544dda85b1221a84114fa41494ddb4f939ce206a22a2a110b4b501a999f4a2d2320d44a4433ce2101cc84890906dbe246734c5a2ecbe5e93042f142c68a34133,0xe889485cc9cbbe39d4cc9ca293d1693940d85241b3110a9a931a724e5]) (by decide+kernel)
def s24d5_3:=s24s 40 [0xdd7861e370649e2d5e0c93c7a2d31f5e2d32f643d60ec3321e3b1e3272f1439e2f0809e2d080e43c7a3a51f1d2e42f1e1f52f161878eccba3e217b05e217905e,0xc9ecc23f0cb1e87c8f597c7e423209e71a3f0c91d8808ec914f178304f178b44f178f0599682e4f17832cf1703e4f17331e906e1f33c5e4691f0ea9e2f5e3d20,0x9fc7e311b]
set_option maxHeartbeats 0 in
theorem s24l5_3:s24L5 s24d5_3:=s24g5 (s24h 53 117 [0x10930a621f888d869efa685305d068a6c2dc32c22d4d09f93fd13f37ea1154521]) (by decide+kernel)
def s24d5_4:=s24s 40 [0x49b04f249184f249044b15b66b2b8adb3495d99c56cae2b67325715bb05715b90570d715b2b8c15b2b8ad86394cb0ad954a25994ae512cc65728990572891857,0xc0973686484b966f06484b9e6f020973c84b8fa974b0c0973a960970c7388f8a3993d9bc7c49e3e3209e1ae3e24f4731fde1f126924b3693c9251c49e8e23f2,0x825e41ac6020973586584b96432c104b9e425c31e41cc87425cb77825e41b6f]
set_option maxHeartbeats 0 in
theorem s24l5_4:s24L5 s24d5_4:=s24g5 (s24h 70 132 [0x2cc4643c66a3461d3e06d65c245853411a293eabf439c1a8956140c230697e564d3695f7a223a8823]) (by decide+kernel)
def s24d5_5:=s24s 40 [0xd48e311d4ae8ea3f0c71f52b9621d2bdc1f52b962132b963292cb3a8f491425cbace63f1b70972d86084b9751ac7e48612e5b6711f84b85996c2e425cba8da3f,0x4e5767b1d9438c2794386395ca1ee15d9e4762028f25a4771012d080e44793d23b880e43d5c101c873186525b1011952d0808fb968ea6413ce9c613d9dc77607,0x642132b87be42b87cdcc8750464e4fb86]
set_option maxHeartbeats 0 in
theorem s24l5_5:s24L5 s24d5_5:=s24g5 (s24h 66 140 [0xcd029091547e2f97b04be3f55193057e0cd068b0309365766e628bfcc5b582cc4564d676a70d4c6b]) (by decide+kernel)
def s24d5_6:=s24s 40 [0x11d93c754113ef0648235de15927de0cb046dbd72419ca0c7f783dc9e1928fa5a0c947b2d33e8f4b37215f205995c6640ff3a90a8c2b8c0590ce50a3f21dc857,0x1f313127821f32790ad82b9d58c2ba41c823de1b7278c48127de0b327a408fc619296c326412c606492c32c324b21928fe5a67f0c92d5e0c947f3d0ea89893ef,0x3e6e2449f03e521cb81f290a5c23bcc4fcc2b24f]
set_option maxHeartbeats 0 in
theorem s24l5_6:s24L5 s24d5_6:=s24g5 (s24h 70 143 [0x39fe7cd9e7a79064c676653a6ed2b3afa74c64cc0aa5567109f93f72554c6afde959281b7e46fcc627513f8ea2333122c906895ac91]) (by decide+kernel)
def s24d5_7:=s24s 40 [0x70d721d23b438f48f6413c619593d23c7e91b7241cc8e6415ee06095ee16895da1476427209ed063d6811e962c82e9628639643e522cb81f29125c0f9b89167c,0x96a8fc35c8e4ae75b20ae92f209e083049e92e3f0b9044f6891da4a8c238f7c82e865c8268c0cb26865a4997032c65cb81960924cf819648b81969225c48f905,0x1a2c7a5aa372d5178c2d527]
set_option maxHeartbeats 0 in
theorem s24l5_7:s24L5 s24d5_7:=s24g5 (s24h 68 68 [0x48ac8ccb6fddf012b8b33006ee4c2c42a8c999206ca7cdf046fa04e34058810008dc848a8b5181]) (by decide+kernel)
def s24d5_8:=s24s 2 [0xd1a3b2d5904f]
set_option maxHeartbeats 0 in
theorem s24l5_8:s24L5 s24d5_8:=s24g5 (s24h 3 28 [18]) (by decide+kernel)
def s24_d_5:=(((s24d5_0++s24d5_1)++(s24d5_2++s24d5_3))++((s24d5_4++s24d5_5)++(s24d5_6++(s24d5_7++s24d5_8))))
theorem s24_l_5:s24L5 s24_d_5:=(LA (LA (LA s24l5_0 s24l5_1) (LA s24l5_2 s24l5_3)) (LA (LA s24l5_4 s24l5_5) (LA s24l5_6 (LA s24l5_7 s24l5_8))))
def s24_x_5:=toC256 s24_d_5
set_option maxHeartbeats 0 in
theorem s24_n_5:322=s24_d_5.length:=by decide+kernel
abbrev s24L6:=LevelN true s24_T 6
theorem s24g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s24_T 5 25 25 322 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s24_PM s24_QM s24_C16 s24_K16 s24_t.perms s24_x_5 Wp hs=true):s24L6 Wp:=levelStep_fast (nl:=322) (nx:=s24_x_5) hs s24_cfg s24_l_5 s24_n_5 rfl h
def s24d6_0:=s24s 40 [0x827f2178b04f97891c7c10760bc10720bc1ae1065e181065e0831312f020832f04186397ae04197820f317820c864b97820cb97820cbc10790bc5820cbc1b23e,0x2f7c045af808bdf031cbdf2e17be662f5ef85ef990bc5be17836c7c13f60bc13f20bc1ae13e5e1813e5e09f1312f0209f2f04f86397ae04f97827f317af04f97,0x33e17be1c2d7c131]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s24l6_0:s24L6 s24d6_0:=s24g6 (s24h 469 28 [0x119347bb82149102aa08c220501190119f0531ce3326d5043a32034c31bd87f41b106e0d40d30dd930285087410c14c474dedb5045b045b13039c106a820f7bd,0x90b5410e881610ef49b25f06c1ce1a941bd44c0e705f0606ca79de83673e20410a4c0eede7ebe5257b93f313040c47b806038d6423f8fcc6189a0b1294c1d46,0x1b1a8ccbde88cc28208b621ef7a181c94cee088c7c0eede6919039218ee082056608436fb0b33528f8252f568a17818327737d304102aa08dd12161787d2dc7a,0x47330afc44a43f77ca23ba19334cb706c145ba073614c0f23836f9fa642733df45b9e910f49b06a0aa88a0884506a0a101a8818e085332388208080e6179a3d]) (by decide+kernel)
def s24d6_1:=s24s 40 [0x16f006396c8447ed223f12f1fb478fcf582f1e905e0d73c5e1878bc784c4bc08f178f06397ae1e2f663c5ebc78bd90f178b1e2f10b8fbe582f7c905e0d7f85e,0xbc12e5d2c12e5d1f1178f88fc9245e4923f15b1b8ad8fca246e5123f181625f46f1f8da8fda4c7e23a3fbc1625d2c1625dc120be0b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s24l6_1:s24L6 s24d6_1:=s24g6 (s24h 400 107 [0xef2604e70137c2026b8099e026384c097ece012dc8095e02538093e024b81047e909563f510123c00457332f701ff8428048736733023faa55011dd9c66fc331,0x92e4c1b0084e16700ace45b8045f2a88a0103c20280157c004172578802a79b3805472677f1c0a7e029b80a5e029380a3e13028b80a1e0dc0a0e027f8477e04,0xba88a4fe0cc309c28fe84e8a0141c012bc9aa0163c9d46657814dc6604a730506efc0b0e3dcf71302bf9218093e47c8e7b815dc5a8052f013fc04bf080ade1dc,0xbc0179d1805d7005df05a0d99dd300bae40173c9b388a1bd98645b0189d166bea1bc3041bb6bea3140b5e3df36180b6e0408b3f8316e2d8507f002d7840169c8,0xe02c8c0cfe4e06770195d18c066f0199c0197d500cae236032780c8e031f80c6e030797f23031780c4e030f80c2e13960183c0c2fe0c4605ff202fba31385817,0x11c0dde037380dbe036b80d9e03c61403438b0dc0d8e0ff00d6ece2fe80d5e03538b034388f7f034b803479800d0]) (by decide+kernel)
def s24d6_2:=s24s 40 [0x5cb5c2b96c85d2c1465e2c2265e109905f182125f2c2125d69f1fb4e8ff20fda6c7ed323f6971fb4a8fc25ec17c25e417c35c25cbe3025cbe0825cb612e18e5b,0x329c85b195c85e1f7c85e32f905f1865e5fc865e5d3a9179d48fce9c5e74e3f2c3f32d1f8fa8fda8c7e1f63f2d60ae58615cb0c2fb508fcb0639]
set_option maxHeartbeats 0 in
theorem s24l6_2:s24L6 s24d6_2:=s24g6 (s24h 319 222 [0x88c1060fe6bd11847486544ac7d304061b8de6efe9e574e7efd18585a388c524472d9a3e8d1969fe0999452a24423ba7d03c348fd230ac8065b884340ec80d4,0x8aacc1380f103aaf3a892361584184b382c7fdd977d83886ee981435e2234350e4d41a9d04c80418101822316c4354166c4183fd44560d93f888c5b0de88c106,0x544183f98d4460d8830412ac1b1060c695c103595a58b5aa5b406a2c520d16300d1058c08611899a3a618ad305b523a359a7e4bf20616909]) (by decide+kernel)
def s24d6_3:=s24s 40 [0x76f23e97af23d97af5a2ee61f9ca8fda9c7f92c15c6642b8cc85f0590bf9031caf73215ee642fb528fcc9c7e50e3f2811f8808ec4047e20390b620390be6523b,0xeac6e7563f4831f8ea8fef4827de184fbc30be64a3bbc64a5b0c91dde0c92d8648fef06497ef09893ef0227de045fbd70bf7b31]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s24l6_3:s24L6 s24d6_3:=s24g6 (s24h 444 239 [0x981704138103e294e6d9c040b8a2618ad300c43022b0236c293b678080f00807460d88a539fd288f3a03ff80fee0c03ef9007d746203f7aa4ff91088c600fce1,0x770085701fdf6aeff289810de42b8082700219d5010be042b98109e1020fc081f01fbc311a603aad85716c454c18bfc041fbbf060106e17130c57980706c0417,0x2b9598dde718a1b836022bc46558debce0229d5111a0dc113e0616c4575130d3e63f6044b8408770223c08570221d4243f0043f990754082f01d8a07e726ee08,0x921bc973de511a1bde15900f1932732b30fb011eece189d808ef035fe08e77bd0235cffa72dde78923317b42e9c2cb4a0eae66ab4c107e8f6f4022fc0ba77fd3,0xff2732a7ac981da4d3824dc092f14774c60125e08c307b27f0049390247c5ab0361493ff42d8090f009076651f66476247bc0ac808af0229c08ff06176b326c2,0x30095f082c6012be04ab93898b06115a7105808f70239cc3158489e920255c092711dade4a493217fdacd00253cc0094727048f86049f9]) (by decide+kernel)
def s24d6_4:=s24s 40 [0xf91e87cdc2e87c8fc3e6e17ee243979216e17b348278ccc4fcc2624f05989e3e63f2d71fb548fc6673178c6f317ac10c97c610c97f310c976f0fc8546e42a3f,0xd5e18e5e32b179958fc8f45e47a3f21b905f21b185fb920af72417c35ee15c86ee16c84c7ed5a3f6ab1f87b8fc31c7f7031cb658a3db858a5d]
set_option maxHeartbeats 0 in
theorem s24l6_4:s24L6 s24d6_4:=s24g6 (s24h 338 271 [0xd99fd404b780b04bb812de289ea30d9a492ecac13a602c62b1216c44681b1837559b6228274c12ce0126e4c1a095f00227cd527fa91a0dc12ce6068259c089cb,0x135ec9247f684140134e04cf8132e10263cd1862d9185ff66d7699ac823303b57c0a00997251a02a550131e68d2bc90ec8e1585b10c510025dc0098703025fc0,0x94bdec42618124ea4710275c18c579a36c2b015ff56c7a8c09cf01c5c4562f4c5b0a0857028026fc0aa0271cc504df80a09bf088c35e80a1b1363136204dba30,0xb9320142e641698143e458287c213a2d38287c5050b8b0141eb785df7afc7280a07161f86827dd1ca09df0271c1fbe79c550a09ef2b7cd9ec13ce0409df234fc,0x6c4542050]) (by decide+kernel)
def s24d6_5:=s24s 40 [0xd0cb1e865822e8658fc32c117c1122f248822f3c905f18f0be41a3f3af1f863c82b863c82f86b86395de06396c8747ed723f6b71fb5a8fee0fdacc7ed6218e5e,0x382625b23b1fb618fc10fdb047ed7e2625e6bd1312f35d8fc64c7e0a413c1482f8c044f0ed045b1591fa4a8fc4c47e084c4b63de3d043de5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s24l6_5:s24L6 s24d6_5:=s24g6 (s24h 392 178 [0x828dc15bdf305078604cc028bc559c04f380145e192740866043380f2e037b80b72534268ecc579a361590934710289cc315a750a1af111a0c45b2326c282230,0x73b5848ef407075440293c17ec0a47028fc9e7049b00e1e8caf3de4487781c1c2e85b2a3b129e70148e62dd4698b742550147e68c282ce20420037fadcf3ea22,0x544c8ca097f0235d5e7bc89c61aa5684e81e00a7f1631589036215c416240ba0d8b7cd029dcc5d459288c0de80537805338b0db38070f54ffd89b10297d180a5,0xa2dd11a26c8c1b111881b116ecd51158281c7c0a6f01d4c999567b4968154ebfc153e02c14ee0cf7cc152e0053f90c021dc2054780e2e053386afdab4a600a87,0x857005438604160261c08ef0631582a73d2503d0589c62b1206c37]) (by decide+kernel)
def s24d6_6:=s24s 35 [0x431f9688fc35c615c35c613c35c617ec0fc65827c81f8c90571920be1663f181fe5f0b91f85c8c2f9c905f0d7385f2391b91c8fceb46e75a3f902624f182624f,0xb347e48a3fb120af62413ec482f86b8fc60fc6dc7e36f20be91b20be1823f0d7b0570d7904f2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s24l6_6:s24L6 s24d6_6:=s24g6 (s24h 368 64 [0xe4c043f981060a8f03d1580e5ea958800ade023385261d3018ee9e61f0557917982a5c0ab7007c156e2c3e0ab70c5640aaf22c4e00aaf22c5b1818039788512,0x9ef080afe6fc3a8c08ac056baa158159e0158e60426055f90aac92620643156723b23dc0c2a62ab3028eec5b670127e0447980e6e02bb84c062e12886456811,0xc121ab0197842394f7cdaa8a1f0503b3660c153e04fb86a80f42e80eae00b0e023fab1544032719824c32a8c213154c0747546056f80e047719824356031f08c,0x486ac066e110c03c057785c603b7802c78091e0ac40293a88a00ad716d9c60b0567805739160abf02661662401c4e56603198774f38504a780ebe430702438c,0xa88a8112e426]) (by decide+kernel)
def s24_d_6:=((s24d6_0++(s24d6_1++s24d6_2))++((s24d6_3++s24d6_4)++(s24d6_5++s24d6_6)))
theorem s24_l_6:s24L6 s24_d_6:=(LA (LA s24l6_0 (LA s24l6_1 s24l6_2)) (LA (LA s24l6_3 s24l6_4) (LA s24l6_5 s24l6_6)))
def s24_x_6:=toC256 s24_d_6
set_option maxHeartbeats 0 in
theorem s24_n_6:275=s24_d_6.length:=by decide+kernel
def s24_d_7:=s24s 28 [0x607f207e1ae3f183f383f1311f8768fc10fde0fc31c7e4363fb83fcc3f2191fde1fda1fe41f9978fcb0fc4247e62a3f0971f8588ff00fcf0fbe0f827c7c1063e,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s24_l_7:LevelN true s24_T 7 s24_d_7:=levelStep_fast (nl:=275) (nx:=s24_x_6) (s24h 729 28 [0x2ab19cf3e7cc3c41ef40cbde92e6bf7bdef7bde9ae4b81b0f7bd35c9718e5ef7a4b9afdef7bdea35c65fbd43de832fde9ae3def7bde9ae24bf7bdef7bd25c4d7,0xa63d1e6e0658f7a8e8c20f6a734cfd67156a9ce29df2cfa1e86277bd4826bfcfc3cb8a35c6b107bdef7a0819d06ce6887b1f399fc7e21d3f2728a6a25ae2252e,0x5782ce2ad7b922bb25fbe7d02f6452b912af7d5aaf0f2e28d71ac5ba4f1ef502764bf14277a07e77a0a7e82af46884d03be99b20f35c508ad4b8acd5d9d93e66,0x4ef656765cf74f43d2880efe2e72910e4b8a35c55fbd041869b47a837f04ef43a54f277ed669cc73048bf7bd36c4407647f6d2e2b5c55c9aec5f04343dce33b4,0x6dea1423411204b48a79ea6725cd99d25a98e46f6143dfbe2fdef4db1829bb0b4ecb5eedda5c56b8ab981db3c50ab7b0d1ea428dfdb392e754afd249779c4aec,0x1eb14bdcbca0d884210187d868760af83b9d9da7d2d9a67f77ff7a0a128a3da429b92188cc2efb327b35fb97d0a0918e7f8e345c0fc4325c51ae2af0d14089ca,0x9a6d468e240789cd1a4c696102fc60ddf0f1d08ac9b05e1b7d88eaef347bf68ffbddf6fef7bdb69794d2ea40420ccd9ad38270cf49eb243f649f64a764e77f64,0x7bffbbede5a4e4a79512de5dcbc997336674df9d7933d95dd973da33fb06c35fb0e4ec479f6c201dfb8ffe0bbedfda827f8113d8b02a95e637ff2d01aed1428,0x4d36a36da7bcab6c888becaaecbded985b2df0e8ec5afe3ec8276cdf7b2b6da351478d2052f62c093c7c]) s24_cfg s24_l_6 s24_n_6 rfl (by decide+kernel)
def s24_x_7:=toC256 s24_d_7
set_option maxHeartbeats 0 in
theorem s24_n_7:28=s24_d_7.length:=rfl
def s24_d_8:=s24s 1 [31]
set_option maxHeartbeats 0 in
theorem s24_l_8:LevelN true s24_T 8 s24_d_8:=levelStep_fast (nl:=28) (nx:=s24_x_7) (s24h 25 28 [0x3bdef7bdef7bdef51b041010d7197]) s24_cfg s24_l_7 s24_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T:Nat:=0xeefaeefaeefaeefa
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
def s25_Z:List SliceD:=[]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s25_QM:List Nat:=[1,4,0x100,0x1000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 3 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:Nat:=0x3eefaee03eefaee
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x1100110011001100,3,[2,4],false):=mkSlice (w:=8) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_2:SliceProp true s26_R s26_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_3:SliceProp true s26_R s26_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_4:SliceProp true s26_R s26_T (0x555500005555,3,[2,1,3],false):=mkSlice (w:=0) s26_B s12_B s12_L (by decide+kernel)
theorem s26_s_5:SliceProp true s26_R s26_T (0xffff0000ffff,4,[0,2,1,3],false):=mkSlice (w:=0) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_6:SliceProp true s26_R s26_T (0x5500550055005500,4,[2,1,4],false):=mkSlice (w:=8) s26_B s10_B s10_L (by decide+kernel)
theorem s26_s_7:SliceProp true s26_R s26_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s26_B s10_B s10_L (by decide+kernel)
theorem s26_s_8:SliceProp true s26_R s26_T (0xf000f000f000f00,3,[0,4,1],false):=mkSlice (w:=8) s26_B s6_B s6_L (by decide+kernel)
theorem s26_s_9:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false):=mkSlice (w:=0) s26_B s21_B s21_L (by decide+kernel)
theorem s26_s_10:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s26_B s19_B s19_L (by decide+kernel)
theorem s26_s_11:SliceProp true s26_R s26_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s26_B s6_B s6_L (by decide+kernel)
theorem s26_s_12:SliceProp true s26_R s26_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s26_B s6_B s6_L (by decide+kernel)
theorem s26_s_13:SliceProp true s26_R s26_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s26_B s13_B s13_L (by decide+kernel)
theorem s26_s_14:SliceProp true s26_R s26_T (0x3333333333333333,6,[0,3,2,4],false):=mkSlice (w:=0) s26_B s7_B s7_L (by decide+kernel)
theorem s26_s_15:SliceProp true s26_R s26_T (0x3333000033330000,3,[0,3,2],false):=mkSlice (w:=16) s26_B s6_B s6_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x1100110011001100,3,[2,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x3300330033003300,4,[0,2,4],false),(0x505000005050000,3,[1,3],false),(0x555500005555,3,[2,1,3],false),(0xffff0000ffff,4,[0,2,1,3],false),(0x5500550055005500,4,[2,1,4],false),(0x5555000055550000,4,[1,2,3],false),(0xf000f000f000f00,3,[0,4,1],false),(0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x5050505050505050,3,[1,3,4],false),(0x3030303030303030,3,[0,3,4],false),(0x5555555555555555,7,[1,2,3,4],false),(0x3333333333333333,6,[0,3,2,4],false),(0x3333000033330000,3,[0,3,2],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s26_s_0
 · exact s26_s_1
 · exact s26_s_2
 · exact s26_s_3
 · exact s26_s_4
 · exact s26_s_5
 · exact s26_s_6
 · exact s26_s_7
 · exact s26_s_8
 · exact s26_s_9
 · exact s26_s_10
 · exact s26_s_11
 · exact s26_s_12
 · exact s26_s_13
 · exact s26_s_14
 · exact s26_s_15
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[(0,1,3)]),(10,[]),(11,[]),(12,[]),(13,[(0,2,3)]),(9,[]),(14,[]),(13,[(3,1,2)]),(15,[]),(13,[(1,0,1)]),(13,[(3,0,3)]),(9,[(0,1,3),(1,4,0)]),(13,[]),(13,[(2,2,3)]),(13,[(0,2,3),(1,4,1)]),(14,[(0,2,3)]),(13,[(3,1,2),(3,4,3)]),(9,[(0,2,3)]),(9,[(3,2,3)]),(9,[(0,2,3),(0,1,3)])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,9,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,4,8,10,16,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def s26_QM:List Nat:=[1,16,0x100,0x400,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 29 29 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (35,7) else (32,7)) else (bif bt v 6 then (23,7) else (20,7))) else (bif bt v 5 then (bif bt v 6 then (16,7) else (14,7)) else (65540,6))) else (bif bt v 4 then (bif bt v 5 then (65538,6) else (17,6)) else (bif bt v 5 then (15,6) else (12,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (11,6) else (7,6)) else (65539,5)) else (bif bt v 4 then (13,5) else (8,5)))) else (bif bt v 2 then (bif bt v 3 then (65544,4) else (65542,4)) else (bif bt v 3 then (65541,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s26s:=Packed.states g_in5 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 5 [0x11e31265e20023c6060bc400eb8da92864cec4863ae23a52]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 32 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
def s26_x_3:=toC256 s26_d_3
set_option maxHeartbeats 0 in
theorem s26_n_3:5=s26_d_3.length:=rfl
def s26_d_4:=s26s 32 [0x47cd8e3e6c51f04793f938314608e98c2e4608e99423c608e9982e4474aa11e23a561d70b12d0c98da92c3b4ec49632623a530ed1823a632c936550ed2c36a69,0xe31264d876630cc4cc11e30304d83aed09c3aed965a1d71812d0478c786628218182f0c211e31e48410c49d78692d97920d430b65e1a875c64de1c875de169b2,0x304cce41b0304cccb811]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=5) (nx:=s26_x_3) (s26h 13 32 [0x27feffafdf097e333ed]) s26_cfg s26_l_3 s26_n_3 rfl (by decide+kernel)
def s26_x_4:=toC256 s26_d_4
set_option maxHeartbeats 0 in
theorem s26_n_4:32=s26_d_4.length:=rfl
abbrev s26L5:=LevelN true s26_T 5
theorem s26g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 4 29 29 32 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s26_PM s26_QM s26_C16 s26_K16 s26_t.perms s26_x_4 Wp hs=true):s26L5 Wp:=levelStep_fast (nl:=32) (nx:=s26_x_4) hs s26_cfg s26_l_4 s26_n_4 rfl h
def s26d5_0:=s26s 40 [0x97423c2c4bc9363f3b11f8c11d238c11d2b8c0b111d338c985896c3b460589ac3b46d4961da23a5b1b5785b11d78532c7365d2c36a5d2c16223a750ed2c16279,0x698fef0478c373688fcccc7cd9e1f64f49f0fb2724f8f91647e1da1f64f2c63e5d2c63a5d184fe4f6cd184f0c5181626b0b9181626d08f181626e27f1f85c858,0x11f70b411e32e1e88ff33c3c91fe62e8c1f3238c31d27b]
set_option maxHeartbeats 0 in
theorem s26l5_0:s26L5 s26d5_0:=s26g5 (s26h 74 32 [0x3704561f6e7b4093c1918521ce1872854692327520de51a54e532d3a867f93e391e30e77e3a860925799f98]) (by decide+kernel)
def s26d5_1:=s26s 40 [0xa4ebc2cb6bbc2dbc181906b2d9785a3af3192db6abc2d8c783026b0c518f0d611e31e1b823de17861c786b1937853193785b0ed18f0d69423f2d91f0478cb86a,0x48370628479782e423cbc3263025b6d91f8eb8f875c64cbc1da11e30dc30c7c9e182f241a4305e16423c63c350c7920c611ef0b411e31e1e9285e16c63c4a335,0x60609342e464833847c827252847978ecc23cbc11e32419823c6]
set_option maxHeartbeats 0 in
theorem s26l5_1:s26L5 s26d5_1:=s26g5 (s26h 90 48 [0xb220f8480880b48e29598bfa2449297de70832032b30c97c19308ec1c8709c0138246661ef883ab5d310f874398894a9e5f]) (by decide+kernel)
def s26d5_2:=s26s 14 [0x18250320da1825025d18dc24f185b24e18dbe4f18dba4f186664e18db64f08f186626608f186626e4a508f186e0c508f186e3b308f186e0b908f186e]
set_option maxHeartbeats 0 in
theorem s26l5_2:s26L5 s26d5_2:=s26g5 (s26h 19 60 [0xd6ea5cdf6d636d8c82d239128e]) (by decide+kernel)
def s26_d_5:=(s26d5_0++(s26d5_1++s26d5_2))
theorem s26_l_5:s26L5 s26_d_5:=(LA s26l5_0 (LA s26l5_1 s26l5_2))
def s26_x_5:=toC256 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5:94=s26_d_5.length:=by decide+kernel
abbrev s26L6:=LevelN true s26_T 6
theorem s26g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s26_T 5 29 29 94 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s26_PM s26_QM s26_C16 s26_K16 s26_t.perms s26_x_5 Wp hs=true):s26L6 Wp:=levelStep_fast (nl:=94) (nx:=s26_x_5) hs s26_cfg s26_l_5 s26_n_5 rfl h
def s26d6_0:=s26s 40 [0x8fc7d45e1f62f0fb1f96385f0ed2c5f39d1d9ce8fcb662e858c8278c0b1278c0b12f9cd8fc6d47e16236a5f3191f88e8fc2c4474be1da1625b0b1785b2c1625d,0x11f8fccac5e47a2f23d1fdc904b19709632e16f348278ccc4fccf0b799e17ee662d8f98fcc747e3aa3fbc309f79e16f21c2f876e42f940]
set_option maxHeartbeats 0 in
theorem s26l6_0:s26L6 s26d6_0:=s26g6 (s26h 280 32 [0xfe3c1a9327460f8c605aa962b4e118f12a7d06b27fe8ca628c23597908ad4884c5d20a1a3c5fa9544ca39892d2b36704e2432c231a77e2846896258bf562dde0,0x806723b82b077326260f8c7730294c47f25826593cc8bc53732c43d931035a60a199e66c11de1e6ca2043b2940cc33686681ff58d333f41dcd64fb42182587f,0x17684927583b6e23cc0e7b9b3b852]) (by decide+kernel)
def s26d6_1:=s26s 40 [0xc384f1931f8768c2798f8fde4825bc905b18f09631e16c835e16de25196cebde16de0c096de18c96c8fde16de48278c784f18f0be71e16c3b5e16c8347e3023f,0x1cbc826860c826860c8278608f43047edc63b183024f0c5184f185024f0b9184f08f184e19208e32413c3147e18a30be1723f0b9185f08f1f0478c2f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s26l6_1:s26L6 s26d6_1:=s26g6 (s26h 419 73 [0xf571e0dce483a75e0b0a8288453de39582bfb06732f3cc08c85cab1786e6c9e4fd8ee234c843832923ac9a580663dc15e13169888a258a75883bc0823b83399b,0x51e30adb83109e0e654d2e44e9970ed74440fd97506320e9471a7050a8f885440e72267b0294bb99598115eb83390e93ddc9806caed1519ee2441799307083b4,0x6a560a2a254a94073781e2fbd5431916442125029690c1b8380ce90bc4f062d2964d2c1be5c0da44b2deb40b1f271524504de05dae97d5b117da765129897027,0x78755647c4d96dcd93aa8c8f88ee214aa5820eb319b175514283343543c45bcad278d550b1e66c89d0152c1c2559dde09a66]) (by decide+kernel)
def s26d6_2:=s26s 2 [0xb2c765963f]
set_option maxHeartbeats 0 in
theorem s26l6_2:s26L6 s26d6_2:=s26g6 (s26h 6 32 [0x8430]) (by decide+kernel)
def s26_d_6:=(s26d6_0++(s26d6_1++s26d6_2))
theorem s26_l_6:s26L6 s26_d_6:=(LA s26l6_0 (LA s26l6_1 s26l6_2))
def s26_x_6:=toC256 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6:82=s26_d_6.length:=by decide+kernel
def s26_d_7:=s26s 17 [0xb03f902f903f0d71f8c178c1f9c1f8768fde0ede0fc86c7f7077987f787f907e587e1623f]
set_option maxHeartbeats 0 in
theorem s26_l_7:LevelN true s26_T 7 s26_d_7:=levelStep_fast (nl:=82) (nx:=s26_x_6) (s26h 292 32 [0xb3dd8cd4c3a93051701cb45aa9256842e2630cd581bafca9512ab8530d5534a41251e3e91aada245108ee69650dd2b30e9bde8b867eb1b41db31dd5d74e588a9,0xe6c965485434a6a42a850a858a3d04d54dde388289555ace04d59a8843737e70846aa5676ca3ba594ea88dd5f476a646e8964c554b88a1526ca2391861a8844,0x11bd0b9a5d50a8b156445046fb9c931a21133255562826f569568945562c2e505596926a7144eba683bb536f344d2112]) s26_cfg s26_l_6 s26_n_6 rfl (by decide+kernel)
def s26_x_7:=toC256 s26_d_7
set_option maxHeartbeats 0 in
theorem s26_n_7:17=s26_d_7.length:=rfl
def s26_d_8:=s26s 1 [31]
set_option maxHeartbeats 0 in
theorem s26_l_8:LevelN true s26_T 8 s26_d_8:=levelStep_fast (nl:=17) (nx:=s26_x_7) (s26h 15 32 [0x6eeeee9ba1d39779]) s26_cfg s26_l_7 s26_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T:Nat:=0x2ee02ee02ee02ee
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=fun _ h=>by cases h
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide+kernel)
def s27_PM:List Nat:=[2,4,8,32,64,0x80,0x200]
def s27_QM:List Nat:=[1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 3 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T:Nat:=0x8aba8aba8aba8aba
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s28_B s6_B s6_L (by decide+kernel)
def s28_Z:List SliceD:=[(0x3333333333333333,3,[0,2,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s28_s_0
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,5,7,9,11,15],[0,2,6,8,10,12,13,14])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,8,16,32,0x80,0x200,0x800,0x8000]
def s28_QM:List Nat:=[1,4,64,0x100,0x400,0x1000,0x2000,0x4000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 4 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T:Nat:=0x888ababa888ababa
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,17,25),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s29_B s27_B s27_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s29_B s17_B s17_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s29_B s28_B s28_L (by decide+kernel)
def s29_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,7,9,11,12,13,15,17,19,23,27,31],[0,2,6,8,10,14,16,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,16,32,0x80,0x200,0x800,0x1000,0x2000,0x8000,0x20000,0x80000,0x800000,0x8000000,0x80000000]
def s29_QM:List Nat:=[1,4,64,0x100,0x400,0x4000,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 3 3 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65539,2) else (1,2)) else (0,1))
def s29s:=Packed.states g_in5 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_5:=s29s 1 [31]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s29h 5 6 [45]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x88f088f088f088f0
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s30_B s12_B s12_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s30_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in4 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_3:=s30s 1 [15]
set_option maxHeartbeats 0 in
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 4 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T:Nat:=0xa8a8afa0a8a8afa0
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,4,5),(1,17,19),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s31_B s30_B s30_L (by decide+kernel)
theorem s31_s_1:SliceProp true s31_R s31_T (0xcccc0000cccc,3,[0,3,2],false):=mkSlice (w:=2) s31_B s12_B s12_L (by decide+kernel)
theorem s31_s_2:SliceProp true s31_R s31_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3,4],false):=mkSlice (w:=1) s31_B s25_B s25_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xcccc0000cccc,3,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3,4],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s31_s_0
 · exact s31_s_1
 · exact s31_s_2
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[5,7,8,9,10,11,13,15,19,21,23,27,29,31],[0,1,2,3,4,6,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s31_QM:List Nat:=[1,2,4,8,16,64,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 3 3 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (0,1))
def s31s:=Packed.states g_in5 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_5:=s31s 1 [31]
set_option maxHeartbeats 0 in
theorem s31_l_5:LevelN true s31_T 5 s31_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s31h 5 6 [5]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T:Nat:=0x1afa1afa1afa1afa
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s32_B s10_B s10_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000]
def s32_QM:List Nat:=[1,4,0x100,0x400,0x2000,0x4000,0x8000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 4 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0x7aa07aa07aa07aa
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) s33_B s3_B s3_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400]
def s33_QM:List Nat:=[1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 4 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T:Nat:=0x788078807880788
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,4,[3,0,1],false):=mkSlice (w:=0) s34_B s1_B s1_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[3,0,1],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[8,0x80,0x100,0x200,0x400]
def s34_QM:List Nat:=[1,2,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 4 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T:Nat:=0x7f007f007f007f0
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],false):=mkSlice (w:=1) s35_B s10_B s10_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x400]
def s35_QM:List Nat:=[1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_4:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 4 [0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T:Nat:=0x2eee2eee2eee2eee
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s36_B s6_B s6_L (by decide+kernel)
def s36_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s36_s_0
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s36_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s36s:=Packed.states g_in4 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_3:=s36s 1 [15]
set_option maxHeartbeats 0 in
theorem s36_l_3:LevelN true s36_T 3 s36_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 4 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def stop_T:Nat:=0x57467766ffe40044
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,17,21),(3,2,10),(4,5,21),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xf000000000,3,[0,1],false):=mkSlice (w:=36) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x22000000220000,3,[2,5],false):=mkSlice (w:=17) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x2000200020002000,3,[4,5],false):=mkSlice (w:=13) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x2222222222222222,6,[3,5,4,2],false):=mkSlice (w:=1) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xaa000000aa0000,4,[2,1,5],false):=mkSlice (w:=17) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xff000000000000,4,[1,2,0],false):=mkSlice (w:=48) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0x2200220022002200,4,[4,5,2],false):=mkSlice (w:=9) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0x2222000022220000,4,[3,2,5],false):=mkSlice (w:=17) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0x20002000200020,3,[4,5],false):=mkSlice (w:=5) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x22002200220022,4,[5,2,4],false):=mkSlice (w:=1) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xf000000000000,3,[0,1],false):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[4,2,1,5],false):=mkSlice (w:=9) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x505000005050,3,[5,1,3],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xf0f000000000,4,[3,0,1],false):=mkSlice (w:=36) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xf0f00000f0f0,6,[5,3,1,0],false):=mkSlice (w:=4) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xff000000ff0000,7,[1,2,0,5],false):=mkSlice (w:=16) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xff0000,3,[2,1,0],false):=mkSlice (w:=16) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xffff000000000000,5,[3,1,2,0],false):=mkSlice (w:=48) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xa000a000a000a000,4,[4,1,5],false):=mkSlice (w:=13) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xa000a000a000a0,4,[4,1,5],false):=mkSlice (w:=5) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xff00ff00000000,5,[2,4,1,0],false):=mkSlice (w:=32) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,5,[3,2,1,5],false):=mkSlice (w:=17) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xc0c0c0c,3,[0,3,4],true):=mkSlice (w:=2) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xc000c000c000c00,3,[4,5,0],false):=mkSlice (w:=10) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[2,4,1,5],false):=mkSlice (w:=1) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xffffffff,6,[4,2,3,1,0],false):=mkSlice (w:=0) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xf000f000f000f0,7,[1,4,0,5],false):=mkSlice (w:=4) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[0,5,3,2,4],true):=mkSlice (w:=2) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xf0f000000000000,4,[3,0,1],false):=mkSlice (w:=48) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xf000f000f000f000,5,[4,1,5,0],false):=mkSlice (w:=12) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0x50505050,3,[4,1,3],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0x55555555,3,[4,1,3],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0x505050505050505,4,[1,3,4,5],false):=mkSlice (w:=0) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xf000f000000000,4,[1,4,0],false):=mkSlice (w:=36) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0x5050505,3,[4,1,3],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0x3000300030003000,4,[4,5,0],false):=mkSlice (w:=12) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xcccccccc,4,[0,3,2,4],true):=mkSlice (w:=2) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0x3333000000000000,3,[3,0,2],false):=mkSlice (w:=48) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xf0f00000f0f,6,[5,3,1,0],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xff00ff,4,[2,4,1,0],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xf0f0f0f000000000,5,[3,1,4,0],false):=mkSlice (w:=36) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xffff0000,4,[3,2,1,0],false):=mkSlice (w:=16) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xf00000000,3,[0,1],false):=mkSlice (w:=32) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xf000f0,3,[4,1,0],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0x3333000033330000,6,[3,0,2,5],false):=mkSlice (w:=16) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0xa000a000a000a00,3,[4,5,1],false):=mkSlice (w:=9) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0x3333333300000000,4,[3,0,2,4],false):=mkSlice (w:=32) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[3,1,2,0,5],false):=mkSlice (w:=16) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xf0f0f0f,4,[4,3,1,0],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xf0000000f00000,3,[1,0,5],false):=mkSlice (w:=20) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0x3333333333333333,9,[3,0,5,4,2],false):=mkSlice (w:=0) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0x3030303000000000,3,[3,0,4],false):=mkSlice (w:=36) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0x30003000300030,4,[0,4,5],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0x3030000030300000,3,[3,0,5],false):=mkSlice (w:=20) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xf0f00000000,4,[3,0,1],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xc000c000c000c000,3,[4,5,0],false):=mkSlice (w:=14) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,9,[4,3,5,1,0],false):=mkSlice (w:=0) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0xf0f00000f0f0000,6,[3,5,1,0],false):=mkSlice (w:=16) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xa0a00000a0a0000,3,[3,5,1],false):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0xf0000000f,4,[5,1,0],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[3,4,1,5,0],false):=mkSlice (w:=4) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,4,[3,4,5,1],false):=mkSlice (w:=1) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62:SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[1,3,0,5],false):=mkSlice (w:=20) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[0,5,3,4],true):=mkSlice (w:=6) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64:SliceProp true stop_R stop_T (0xf0f0f0f0,4,[4,1,0,3],false):=mkSlice (w:=4) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65:SliceProp true stop_R stop_T (0x3030303030303030,6,[3,0,4,5],false):=mkSlice (w:=4) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66:SliceProp true stop_R stop_T (0x50500000505,3,[5,1,3],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xf000000000,3,[0,1],false),(0x22000000220000,3,[2,5],false),(0x2000200020002000,3,[4,5],false),(0x2222222222222222,6,[3,5,4,2],false),(0xaa000000aa0000,4,[2,1,5],false),(0xff000000000000,4,[1,2,0],false),(0x2200220022002200,4,[4,5,2],false),(0x2222000022220000,4,[3,2,5],false),(0x20002000200020,3,[4,5],false),(0x22002200220022,4,[5,2,4],false),(0xf000000000000,3,[0,1],false),(0xaa00aa00aa00aa00,5,[4,2,1,5],false),(0x505000005050,3,[5,1,3],false),(0xf0f000000000,4,[3,0,1],false),(0xf0f00000f0f0,6,[5,3,1,0],false),(0xff000000ff0000,7,[1,2,0,5],false),(0xff0000,3,[2,1,0],false),(0xffff000000000000,5,[3,1,2,0],false),(0xa000a000a000a000,4,[4,1,5],false),(0xa000a000a000a0,4,[4,1,5],false),(0xff00ff00000000,5,[2,4,1,0],false),(0xaaaa0000aaaa0000,5,[3,2,1,5],false),(0xc0c0c0c,3,[0,3,4],true),(0xc000c000c000c00,3,[4,5,0],false),(0xaa00aa00aa00aa,5,[2,4,1,5],false),(0xffffffff,6,[4,2,3,1,0],false),(0xf000f000f000f0,7,[1,4,0,5],false),(0xcccccccccccccccc,6,[0,5,3,2,4],true),(0xf0f000000000000,4,[3,0,1],false),(0xf000f000f000f000,5,[4,1,5,0],false),(0x50505050,3,[4,1,3],false),(0x55555555,3,[4,1,3],false),(0x505050505050505,4,[1,3,4,5],false),(0xf000f000000000,4,[1,4,0],false),(0x5050505,3,[4,1,3],false),(0x3000300030003000,4,[4,5,0],false),(0xcccccccc,4,[0,3,2,4],true),(0x3333000000000000,3,[3,0,2],false),(0xf0f00000f0f,6,[5,3,1,0],false),(0xff00ff,4,[2,4,1,0],false),(0xf0f0f0f000000000,5,[3,1,4,0],false),(0xffff0000,4,[3,2,1,0],false),(0xf00000000,3,[0,1],false),(0xf000f0,3,[4,1,0],false),(0x3333000033330000,6,[3,0,2,5],false),(0xa000a000a000a00,3,[4,5,1],false),(0x3333333300000000,4,[3,0,2,4],false),(0xffff0000ffff0000,9,[3,1,2,0,5],false),(0xf0f0f0f,4,[4,3,1,0],false),(0xf0000000f00000,3,[1,0,5],false),(0x3333333333333333,9,[3,0,5,4,2],false),(0x3030303000000000,3,[3,0,4],false),(0x30003000300030,4,[0,4,5],false),(0x3030000030300000,3,[3,0,5],false),(0xf0f00000000,4,[3,0,1],false),(0xc000c000c000c000,3,[4,5,0],false),(0xf0f0f0f0f0f0f0f,9,[4,3,5,1,0],false),(0xf0f00000f0f0000,6,[3,5,1,0],false),(0xa0a00000a0a0000,3,[3,5,1],false),(0xf0000000f,4,[5,1,0],false),(0xf0f0f0f0f0f0f0f0,9,[3,4,1,5,0],false),(0xa0a0a0a0a0a0a0a,4,[3,4,5,1],false),(0xf0f00000f0f00000,4,[1,3,0,5],false),(0xc0c0c0c0c0c0c0c0,4,[0,5,3,4],true),(0xf0f0f0f0,4,[4,1,0,3],false),(0x3030303030303030,6,[3,0,4,5],false),(0x50500000505,3,[5,1,3],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[(0,2,3)]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(15,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[(0,2,3)]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(26,[]),(33,[]),(34,[]),(35,[]),(15,[(3,0,3)]),(36,[]),(37,[]),(38,[]),(26,[(3,0,3)]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(15,[(2,2,3)]),(15,[(3,1,2)]),(46,[]),(38,[(1,1,3)]),(47,[(0,3,4),(1,5,0)]),(48,[]),(49,[]),(38,[(1,2,3)]),(50,[(2,1,2)]),(51,[]),(15,[(0,1,2)]),(47,[(0,3,4)]),(26,[(2,2,3)]),(50,[(0,1,2)]),(52,[]),(53,[]),(50,[(1,0,2)]),(54,[]),(55,[]),(56,[(0,2,4),(1,5,1)]),(50,[(0,1,2),(1,5,0)]),(50,[(3,2,3)]),(50,[(0,1,2),(2,1,2)]),(50,[(0,2,3)]),(50,[(0,1,2),(3,5,0)]),(56,[(1,1,4),(0,5,2)]),(47,[(3,3,4)]),(57,[]),(47,[(2,3,4)]),(50,[(3,0,2)]),(50,[]),(14,[(1,2,3)]),(50,[(3,0,1)]),(47,[(3,1,4)]),(58,[]),(59,[]),(47,[(0,3,4),(1,5,1)]),(50,[(3,2,3),(3,5,1)]),(50,[(2,0,2)]),(47,[(2,3,4),(1,5,1)]),(60,[(0,3,4),(1,5,0)]),(56,[(3,2,4),(1,5,3)]),(50,[(0,3,4),(0,1,2)]),(50,[(2,3,4),(0,1,2)]),(60,[(3,3,4),(1,5,2)]),(50,[(0,3,4),(2,1,2)]),(47,[(1,3,4)]),(50,[(0,3,4),(3,2,3)]),(61,[]),(50,[(0,1,2),(0,5,3)]),(62,[]),(47,[(0,3,4),(2,3,4)]),(47,[]),(47,[(3,1,3),(0,5,4)]),(63,[]),(56,[(0,2,4),(1,1,4)]),(47,[(1,1,3),(0,5,4)]),(47,[(3,2,3),(0,3,4)]),(50,[(0,1,3)]),(50,[(0,0,2)]),(47,[(3,1,3)]),(47,[(3,1,4),(3,5,3)]),(50,[(2,1,2),(0,5,3)]),(56,[]),(47,[(1,1,3)]),(56,[(2,2,4)]),(50,[(0,3,4)]),(56,[(0,2,4)]),(56,[(3,2,4)]),(64,[]),(56,[(1,2,4)]),(56,[(2,2,3),(1,3,4)]),(50,[(2,3,4),(2,1,2)]),(47,[(2,3,2),(0,3,4),(1,6,0)]),(60,[(0,3,4),(1,5,2)]),(50,[(2,3,4)]),(47,[(1,1,4)]),(50,[(0,0,1)]),(50,[(0,3,4),(3,5,1)]),(56,[(1,3,4),(0,5,2)]),(50,[(3,2,3),(0,1,2)]),(56,[(3,1,4),(0,2,4)]),(60,[(1,3,4)]),(60,[(0,3,4)]),(60,[(2,3,4)]),(60,[(1,2,4),(0,5,3)]),(56,[(1,1,4)]),(47,[(0,2,3),(0,3,4)]),(47,[(3,2,3)]),(47,[(1,1,4),(0,5,3)]),(50,[(0,2,3),(3,5,1)]),(56,[(1,2,3),(0,5,4)]),(47,[(3,2,3),(3,1,4)]),(50,[(3,0,1),(0,1,2)]),(50,[(0,1,2),(3,5,3)]),(60,[(3,3,4)]),(14,[(1,1,3)]),(56,[(0,2,4),(3,5,1)]),(47,[(0,2,3)]),(50,[(0,1,4)]),(56,[(1,1,4),(2,5,2)]),(60,[(3,2,3)]),(56,[(3,1,4)]),(56,[(1,3,4)]),(47,[(0,3,4),(2,5,1)]),(56,[(1,1,3)]),(60,[(1,2,4)]),(50,[(0,0,3)]),(60,[(1,2,3)]),(60,[(3,2,3),(1,2,4)]),(56,[(1,1,2)]),(56,[(2,2,3)]),(50,[(2,0,2),(3,5,1)]),(60,[(3,2,3),(3,5,4)]),(56,[(1,2,3)]),(26,[(0,1,2)]),(15,[(3,1,2),(3,4,3)]),(47,[(1,1,3),(3,1,4)]),(60,[(3,2,3),(0,5,4)]),(56,[(0,2,4),(1,5,3)]),(60,[(1,2,3),(0,5,4)]),(60,[(3,2,4)]),(56,[(3,1,2)]),(50,[(0,0,2),(1,0,2)]),(50,[(0,1,4),(0,1,2)]),(50,[(2,1,4)]),(50,[(2,1,4),(3,5,3)]),(56,[(2,1,2),(3,5,4)]),(56,[(2,2,3),(3,5,4)]),(56,[(1,4,1),(2,0,2),(3,6,5)]),(47,[(2,3,1),(0,5,4),(1,6,0)]),(65,[]),(50,[(0,3,4),(1,0,2)]),(56,[(3,3,4)]),(56,[(2,2,3),(0,5,4)]),(47,[(0,3,2),(0,3,4),(1,6,0)]),(47,[(1,3,1),(0,5,4),(1,6,0)]),(47,[(2,3,4),(3,2,3)]),(47,[(3,1,4),(0,2,3)]),(60,[]),(56,[(2,0,2),(2,2,4)]),(56,[(2,0,2),(1,3,4)]),(50,[(0,3,4),(3,0,2)]),(56,[(2,0,2),(1,1,4)]),(47,[(3,1,4),(0,3,4)]),(50,[(2,3,4),(3,5,1)]),(56,[(1,4,1),(0,5,2),(3,6,0)]),(50,[(0,1,2),(1,5,0),(0,4,3)]),(56,[(2,2,3),(1,1,3)]),(50,[(0,4,3),(2,1,5),(2,3,2)]),(56,[(1,4,1),(0,5,2),(2,0,2)]),(56,[(2,0,2),(1,1,3)]),(56,[(0,0,1)]),(14,[(2,2,3)]),(50,[(0,3,4),(0,0,3)]),(56,[(2,0,2)]),(56,[(0,0,1),(1,1,4)]),(47,[(3,2,3),(0,5,4)]),(50,[(0,0,3),(1,5,2)]),(47,[(3,2,3),(1,1,4)]),(47,[(2,3,4),(0,3,4),(1,6,0)]),(50,[(3,0,3)]),(47,[(3,3,4),(1,5,2)]),(56,[(1,4,1),(0,5,2),(1,1,6)]),(47,[(3,1,4),(2,3,4)]),(47,[(0,3,4),(1,5,1),(1,5,0)]),(47,[(1,1,3),(2,5,2)]),(56,[(0,0,1),(1,5,2)]),(56,[(1,2,3),(2,5,4)]),(56,[(2,0,2),(3,3,4)]),(56,[(2,0,2),(3,1,4)]),(47,[(3,2,3),(2,5,1)]),(56,[(1,3,4),(2,5,1)]),(56,[(1,4,3),(0,5,2),(1,6,1)]),(56,[(1,4,1),(0,4,2),(0,1,0)]),(56,[(2,0,2),(2,2,3)]),(47,[(3,2,3),(2,5,4)]),(56,[(1,1,4),(0,5,0)]),(56,[(1,4,1),(0,1,0),(1,6,2)]),(47,[(3,2,3),(3,5,4)]),(14,[(1,1,3),(0,4,0)]),(56,[(2,0,2),(0,2,4)]),(56,[(1,4,1),(0,5,0),(0,5,2)]),(50,[(0,1,4),(3,5,3)]),(56,[(0,2,4),(0,0,1)]),(50,[(2,1,2),(3,5,3)]),(56,[(2,2,3),(1,5,1)]),(56,[(0,2,4),(3,5,0)]),(60,[(0,3,4),(1,0,4)]),(50,[(3,2,3),(0,1,4)]),(56,[(1,4,1),(0,5,2),(0,1,0)]),(47,[(0,3,4),(1,1,4)]),(47,[(2,3,2),(0,5,4),(1,6,0)]),(56,[(1,1,2),(0,5,4)]),(56,[(1,1,3),(1,1,2)]),(56,[(1,1,4),(1,1,2)]),(56,[(2,2,3),(3,5,0)]),(47,[(2,3,2),(2,3,4),(1,6,1)]),(56,[(3,1,2),(0,5,4)]),(47,[(3,2,3),(1,5,4)]),(56,[(1,3,4),(3,2,4)]),(56,[(3,3,4),(1,3,4)]),(56,[(2,2,3),(0,0,1)]),(50,[(0,2,3),(0,1,2)]),(56,[(0,1,4)]),(56,[(2,1,2),(1,5,4)]),(56,[(3,1,2),(2,5,3)]),(47,[(1,3,4),(2,5,2)]),(56,[(1,1,3),(0,5,0)]),(56,[(2,4,3),(0,5,2),(1,6,1)]),(56,[(2,1,2)]),(56,[(0,4,2),(1,5,1),(2,0,2)]),(47,[(1,1,3),(2,5,4)]),(56,[(0,4,2),(1,5,1),(3,5,0)]),(56,[(1,3,4),(0,0,1)]),(56,[(0,4,2),(1,5,1),(0,6,0)]),(56,[(1,4,1),(0,4,2),(0,1,0),(1,7,2)]),(47,[(3,2,3),(1,5,1)]),(26,[(3,1,2)]),(56,[(1,1,3),(2,5,4)]),(56,[(0,1,2)]),(56,[(1,1,3),(1,5,4)]),(56,[(0,4,2),(0,1,0),(1,5,6)]),(50,[(0,1,2),(1,5,0),(2,3,2)]),(56,[(2,1,3)]),(50,[(0,4,3),(2,1,5),(3,6,2)]),(56,[(0,0,1),(2,2,4)]),(50,[(2,3,2),(3,5,1),(1,6,0)]),(50,[(0,1,2),(1,5,0),(3,5,3)]),(56,[(2,2,4),(0,2,4)]),(56,[(3,3,4),(1,5,1)]),(56,[(3,3,2),(0,1,0),(1,5,6)]),(50,[(0,2,3),(2,1,4)]),(50,[(0,1,2),(0,4,3),(2,3,2)]),(56,[(0,4,2),(1,5,1),(0,1,0)]),(26,[(3,1,2),(3,4,3)]),(56,[(2,1,2),(1,5,3)]),(66,[]),(56,[(1,1,2),(2,5,3)]),(56,[(0,0,1),(3,3,4)]),(56,[(2,1,4)]),(50,[(3,2,3),(0,1,3)]),(56,[(0,2,4),(1,2,4)]),(50,[(0,0,3),(3,5,2)]),(50,[(0,1,4),(0,1,2),(1,6,0)]),(56,[(3,1,4),(1,5,3)]),(56,[(2,2,4),(3,5,0)]),(50,[(0,4,3),(0,0,3),(1,6,2)]),(56,[(0,4,2),(0,1,0),(1,6,2)]),(50,[(0,1,3),(0,1,2)]),(47,[(2,3,2),(2,5,4),(1,6,1)]),(50,[(2,0,2),(3,0,2)]),(50,[(3,2,3),(2,1,4)]),(56,[(3,1,4),(2,2,4)]),(56,[(2,2,4),(1,5,3)]),(60,[(1,4,0),(0,4,3),(0,5,1)]),(56,[(1,4,3),(3,3,2),(3,6,4)]),(47,[(0,3,4),(1,5,0),(1,1,6)]),(60,[(2,3,4),(1,5,1)]),(50,[(0,1,3),(0,5,4)]),(56,[(2,2,3),(1,5,4)]),(56,[(1,4,1),(0,1,0),(2,5,2)]),(56,[(1,1,4),(2,5,3)]),(47,[(0,3,4),(1,5,0),(2,3,6)]),(56,[(2,1,3),(1,5,4)]),(50,[(0,1,4),(3,5,3),(0,1,2)]),(50,[(0,0,2),(1,0,2),(3,5,6)]),(56,[(3,3,4),(3,5,2)]),(56,[(3,1,4),(3,5,0)]),(56,[(3,3,4),(1,1,3)]),(56,[(2,2,3),(2,5,4)]),(56,[(2,1,4),(1,5,3)]),(50,[(1,0,2),(0,5,3)]),(56,[(3,1,4),(3,5,2)]),(56,[(2,4,3),(1,5,1),(0,1,0)]),(56,[(1,1,3),(3,5,4)]),(56,[(3,2,4),(2,2,4)]),(47,[(2,3,4),(3,5,1)]),(56,[(1,1,3),(0,5,4)]),(56,[(0,4,2),(1,4,2),(3,5,6)]),(50,[(3,0,2),(3,2,3)]),(50,[(3,0,2),(3,5,3)]),(50,[(3,2,3),(0,2,3)]),(56,[(1,4,1),(0,4,2),(1,6,1)]),(50,[(0,1,2),(3,4,3),(3,6,1)]),(56,[(2,2,4),(1,1,4)]),(56,[(1,3,1),(3,4,5),(2,0,2)]),(60,[(1,4,0),(2,5,3),(1,6,2)]),(50,[(0,1,4),(2,3,2),(3,6,1)]),(56,[(3,1,4),(1,1,4)]),(47,[(2,3,4),(1,5,1),(2,3,6)]),(56,[(2,2,4),(1,5,1)]),(50,[(0,1,2),(3,5,1),(1,5,0)]),(56,[(1,4,3),(1,5,1),(0,6,2)]),(50,[(3,0,1),(0,1,4)]),(50,[(2,1,4),(3,5,3),(0,6,2)]),(56,[(1,4,1),(0,5,2),(0,1,0),(1,6,7)]),(50,[(3,2,3),(1,5,0)]),(56,[(1,1,3),(0,5,2)]),(56,[(3,4,2),(2,0,2),(1,6,5)]),(56,[(1,1,2),(2,5,4)]),(50,[(0,4,3),(2,3,2),(3,6,1)]),(56,[(1,4,3),(0,5,2),(0,1,0)]),(60,[(1,0,4),(0,5,3)]),(50,[(0,1,2),(1,5,0),(0,3,2)]),(56,[(1,2,4),(2,5,3)]),(50,[(0,1,2),(3,5,3),(0,4,3)]),(47,[(0,3,4),(2,5,1),(1,6,0)]),(56,[(2,1,3),(3,5,4)]),(56,[(1,4,3),(2,5,1),(2,0,2)]),(56,[(1,3,1),(3,4,5),(3,3,2)]),(47,[(0,3,4),(1,5,0),(1,1,4)]),(56,[(1,4,3),(0,1,0),(1,6,2)]),(56,[(1,4,1),(0,1,0),(3,6,5)]),(56,[(3,1,2),(2,5,4)]),(47,[(2,3,2),(3,5,4),(1,1,6)]),(50,[(0,1,3),(0,1,2),(1,6,0)]),(56,[(2,4,3),(1,5,1),(2,0,2)]),(56,[(1,3,1),(3,3,2),(3,6,4)]),(50,[(0,1,2),(1,5,0),(0,5,3)]),(50,[(0,2,3),(0,1,4)]),(50,[(0,4,3),(1,0,2),(0,3,6)]),(47,[(2,3,2),(2,5,1),(3,6,4)]),(60,[(3,2,3),(1,0,4)]),(60,[(1,4,0),(2,4,3),(1,6,2)]),(56,[(0,4,2),(1,5,1),(2,0,2),(3,7,6)]),(47,[(2,3,4),(1,5,1),(2,3,6),(1,7,0)]),(50,[(0,1,4),(0,1,2),(3,6,0)]),(47,[(0,3,4),(2,5,1),(3,6,3)]),(60,[(1,0,4),(2,5,3)]),(56,[(1,1,4),(2,5,0)]),(50,[(0,1,2),(3,5,1),(3,5,0)]),(60,[(1,4,0),(0,4,3),(1,6,2)]),(60,[(1,4,0),(0,4,3),(2,5,3)]),(56,[(1,4,1),(2,5,0),(0,5,2)]),(47,[(2,3,4),(0,2,3)]),(60,[(3,3,4),(1,0,4)]),(56,[(2,4,3),(0,1,0),(1,6,2)]),(60,[(1,0,4)]),(56,[(1,4,1),(0,4,2),(0,1,0),(3,7,5)]),(56,[(0,2,4),(2,3,4)]),(50,[(0,1,4),(0,1,2),(3,6,0),(1,7,5)]),(47,[(0,3,4),(3,5,3),(1,6,1)]),(56,[(3,2,4),(3,5,3)]),(47,[(2,3,2),(1,5,4),(3,1,6)]),(56,[(1,1,4),(0,3,4)]),(57,[(0,1,3)]),(56,[(1,4,3),(0,5,2),(0,1,0),(1,6,7)]),(47,[(3,1,4),(2,3,2),(1,6,1)]),(60,[(3,1,4)]),(60,[(1,4,0),(1,2,3),(0,4,6)]),(60,[(1,4,0),(0,4,3),(3,1,5)]),(60,[(1,0,4),(1,2,3)]),(50,[(0,4,3),(3,0,2),(3,6,3)]),(50,[(2,1,4),(3,5,3),(2,3,2)]),(50,[(0,4,3),(2,3,2),(1,6,0)]),(50,[(0,4,3),(2,3,2),(3,6,1),(1,7,0)]),(60,[(1,0,4),(2,5,1)]),(56,[(1,3,4),(0,3,4)]),(60,[(3,3,4),(1,5,0)]),(60,[(1,4,0),(0,5,3),(2,5,3)]),(60,[(2,3,4),(1,0,4)]),(50,[(0,1,2),(1,5,0),(3,5,3),(0,4,3)]),(60,[(1,4,0),(0,4,3),(3,1,5),(2,7,3),(3,8,5)]),(56,[(1,1,4),(0,1,4)]),(50,[(0,1,2),(1,5,0),(0,4,3),(2,3,2)]),(60,[(1,0,4),(0,5,1)]),(56,[(3,2,4),(2,3,4)]),(60,[(3,2,4),(1,5,0)]),(56,[(2,4,3),(1,5,1),(0,6,2)]),(60,[(1,4,0),(3,1,5),(2,6,3)]),(47,[(2,3,2),(0,3,4),(3,6,3)]),(60,[(3,1,4),(1,5,0)]),(56,[(1,4,3),(2,4,2),(3,6,5)]),(56,[(1,4,3),(0,5,2),(0,1,0),(1,7,2)]),(60,[(3,1,4),(3,5,3)]),(47,[(0,3,4),(3,5,3),(1,5,1)]),(60,[(1,4,0),(3,1,5),(0,6,3)]),(56,[(2,4,3),(1,5,1),(0,1,0),(1,7,2)]),(60,[(1,2,4),(2,5,1)]),(60,[(3,1,4),(1,5,2)]),(60,[(1,4,0),(0,4,3),(3,1,5),(0,7,3)]),(50,[(0,1,4),(0,1,2),(3,6,3)]),(56,[(1,1,3),(0,3,4)]),(56,[(2,0,2),(2,3,4)]),(60,[(1,4,0),(0,4,3),(3,1,5),(2,7,3)]),(56,[(1,4,1),(0,1,0),(1,6,2),(0,5,2)]),(50,[(0,1,4),(0,1,2),(2,3,2)]),(56,[(0,3,4)]),(60,[(1,1,2),(3,5,4)]),(60,[(3,1,3),(0,5,4)]),(50,[(0,1,4),(0,1,2),(1,6,0),(2,3,2)]),(50,[(0,1,4),(0,1,2),(1,6,0),(3,6,3)]),(60,[(3,1,4),(1,0,4)]),(47,[(2,3,2),(2,5,1),(1,5,4)]),(56,[(3,1,4),(2,1,4)]),(56,[(0,0,1),(0,3,4)]),(47,[(0,3,4),(3,5,3),(1,6,1),(2,3,2)]),(50,[(0,4,3),(2,1,5),(3,6,2),(3,7,3)]),(56,[(0,0,1),(2,1,4)]),(56,[(1,1,2),(0,3,4)]),(50,[(0,1,4),(2,3,2),(3,6,1),(1,7,0)]),(50,[(0,4,3),(3,0,2),(2,3,2)]),(56,[(2,0,2),(0,3,4)]),(50,[(0,1,3),(0,1,2),(2,3,2)]),(56,[(2,3,4)]),(50,[(0,1,3),(0,1,2),(1,6,0),(3,6,3)]),(56,[(2,4,3),(1,5,1),(2,0,2),(3,7,6)]),(50,[(0,1,3),(0,1,2),(1,6,0),(2,3,2)]),(56,[(2,2,4),(1,5,0)]),(50,[(0,1,3),(0,1,2),(3,6,3)]),(50,[(3,0,2),(0,2,3)]),(56,[(2,2,4),(0,3,4)]),(56,[(3,3,4),(2,3,4)]),(38,[(1,1,3),(0,4,0)]),(56,[(3,1,4),(0,3,4)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[2,6,18,21,22,23,24,25,26,27,28,29,30,31,33,34,37,38,40,41,42,44,45,46,49,50,54,56,57,58,60,62],[0,1,3,4,5,7,8,9,10,11,12,13,14,15,16,17,19,20,32,35,36,39,43,47,48,51,52,53,55,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[4,64,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x400000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x2000000000000,0x4000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,8,16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x100000000,0x800000000,0x1000000000,0x8000000000,0x80000000000,0x800000000000,0x1000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 466 466 0xffffffff 32 32 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (94,11) else (83,11)) else (bif bt v 10 then (79,11) else (69,11))) else (bif bt v 9 then (bif bt v 10 then (65,11) else (33,11)) else (73,10))) else (bif bt v 8 then (bif bt v 9 then (70,10) else (68,10)) else (bif bt v 9 then (66,10) else (64,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (60,10) else (59,10)) else (bif bt v 9 then (56,10) else (54,10))) else (bif bt v 8 then (bif bt v 9 then (53,10) else (52,10)) else (bif bt v 9 then (50,10) else (24,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (72,9) else (61,9)) else (bif bt v 8 then (58,9) else (57,9))) else (bif bt v 7 then (bif bt v 8 then (55,9) else (51,9)) else (bif bt v 8 then (49,9) else (46,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (45,9) else (43,9)) else (bif bt v 8 then (41,9) else (39,9))) else (bif bt v 7 then (bif bt v 8 then (23,9) else (22,9)) else (bif bt v 8 then (16,9) else (12,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (10,9) else (9,9)) else (bif bt v 8 then (7,9) else (5,9))) else (bif bt v 7 then (48,8) else (44,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (42,8) else (37,8)) else (bif bt v 7 then (35,8) else (34,8))) else (bif bt v 6 then (bif bt v 7 then (20,8) else (14,8)) else (bif bt v 7 then (11,8) else (8,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (4,8) else (3,8)) else (65544,7)) else (bif bt v 6 then (36,7) else (32,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (31,7) else (30,7)) else (bif bt v 6 then (29,7) else (27,7))) else (bif bt v 5 then (bif bt v 6 then (26,7) else (25,7)) else (bif bt v 6 then (19,7) else (18,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (17,7) else (15,7)) else (bif bt v 6 then (13,7) else (6,7))) else (bif bt v 5 then (65541,6) else (65540,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (65539,5)) else (bif bt v 4 then (65538,5) else (65537,5))) else (bif bt v 3 then (65543,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 15 [0x3728a08040892c2004ab40892c216d8040820a0a549c4406146b0408a2d82230ca2d80e30c47c03044812538c00c1020851601820451601818649666f30cd502,0x8010232e714008121f30c2003b54ab4082]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=0) (nx:=[]) (stoph 4 469 [0x34eb4eb369d]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:15=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 466 466 15 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=15) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0xe0520610cec01c41001489c5a026451c6132dd255b738c497249666f30435033379866a71684af84796c7028e3d8e040ce31c728f406c8bba5697267212620f8,0xa40080940050b14600891411f60518c00c0675031801808aa0741808a9961980a38c3002489120d4181c633610100408a3dbac9b0c41c5040c31070116818620,0xc1120500200608140080182441047c03048820c00c0675424a700c0da6801808aa14106006022aa1046ed60790600c1122419a006091040bd00c1223b70015a7,0xc00]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 29 469 [0x1180a47d4fd0a0468ba512f4a5bb42cd408e595a2]) (by decide+kernel)
def stopd5_1:=stops 40 [0x454cb6022a242658c6022a890308516c0e3d012248e33412248e30c4050c22d030c4050c520631808a8e40c6186070840400885020823e0802250bc0400c122,0x48b038fc1060719a20c052063233044808c8cc0e114520c0c314520c0e31456051c01456071c020c0e3801067d8244122c0674cb2051ac0da203180cea06122c,0x1450488c318966c0e128b60518c5b014718cbb014750c19760710c4b16071e80916071900bd60618620c022d030c4180a40c805eb038c33008b38cd0]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 23 473 [0x28da366dfe5408c3650232fde9c6142a14]) (by decide+kernel)
def stopd5_2:=stops 40 [0x80488504a4d91c6282de251862dd2471c00c48e32db14150c9210c4057c485038d486851228ddf1911aba024412240c31004242818a29004442818a290048903,0xf52455926f32ac374516f99700204374e30811867a718c18409238cb0cb92149404d981464841410076a8112584141008112596d8064818a0a54b238c216d8a0,0x4a4c5197002052dce38010296a71b7b8409238e00408919c700204334e38032e48ea08119714754008113338c20460cb9c50087c91961023087ce38067e48e36,0x1dc8a22e00c59238c58]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 35 477 [0xcd0460c61185016611a7692c13846d19b308c634ecc661b0c]) (by decide+kernel)
def stop_d_5:=(stopd5_0++(stopd5_1++stopd5_2))
theorem stop_l_5:stopL5 stop_d_5:=(LA stopl5_0 (LA stopl5_1 stopl5_2))
def stop_x_5:=toC256 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:120=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 466 466 120 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=120) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x83a084a4ef5c203e5c205421387080eecf928f7080f91c7177407c8bbb84032e9c4c6f92cf6141479ec282067994541127c14546727c20541267c20541262138,0xb500a8224fcd08211e4c92be1175b0f0a3cf60819e3cdc08b956e12b4bb70812e4f9713051d6e261709b638ee261b6e260819d7b1c167b1c4c3cdc2010292970,0xe48b197a22e60bd301325cec305a980991c7ca5d982f4724c1c3e410e4983e6804c95618264b30c60]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 71 469 [0x3581bd34d626882321642c7023063efc4211c61c230c18c2882b46b308cefc4e22bf5f0c433b711033105]) (by decide+kernel)
def stopd6_1:=stops 40 [0x7b051c51e7b040c51cf324d1172af6126967b04d451e7b04d440cf380090084a445c40529ba0840448a4a507a547c0241d152500872451d61322871d61cbb0b7,0xc7b010819c7b260559abb0494b5d948b61030992af604c967b063451cfb063440ce7d849e5b82ec11229294c104558b2824bf32f60b28234c59410a32d2f4515,0x6fb245d9a08a2ae0029865a63822accde60869c698b30cd4f2d80851c7b130c11c7b09167b02acb5d83011]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 106 475 [0xde90c7a4b25933a2c525437e8411b42b4406f9694b14fd2055b92c49fa037cb4833588af95f3dc16b457d29622be96b49bac5ac457ebe7514736cc5ac]) (by decide+kernel)
def stopd6_2:=stops 40 [0x84c957e0264ab3413228eb801325584cb819563121325cb8084c96613299228eb6ff0992ec45c26451d622e4851d683b121494a084485254dfa48bb4031248f9,0x792828a8f84cd0455971821465f810504719a105042923c408b38020a08e3d09965bb838a2af402402923800900fca522ce13228eb8413228eb0997051475867,0x268822adc2c5a5b1c6e12d8b3c40851c78933c11c788916789c1678a916d8860238f1021b938f11454]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 96 477 [0x662042099a408a3a37c7a52c6684cd988258cd11ecda47433112588af82051e9448818740230a6b1a9adbfd6bbf2f7ebb4821f287c828e5]) (by decide+kernel)
def stopd6_3:=stops 40 [0x34a0121e41a9143c839ca2a3e0310281168986205052264068c9320346598429128c2001a33ca0040051120c00a224494049883e4d0c10a38dc3451569a628ab,0xc69401e09e234a24a00f11a5a400f233b0055862dd2879862833279060ab2878862950f20c40a5044c3092943c4a1df96634ad8b30c5151e434aa0b30c60a1e2,0x142e52ccb0d1883c4b26a883c71182878802912ac69403899a634ae2200d31a500e1e718d299d8038ccec03238]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 173 480 [0x4480230420c4204209710825c30a188166eb340908157c421a81147691d089f5f2b744cc422a883134457ebe212008da57e18512686948af0a699a37c7a457d2,0xd1a810334218c414d341a63529882a046210266905]) (by decide+kernel)
def stopd6_4:=stops 40 [0xe14503ac3385079867110e309170559070116658620e0d320e1c6cdb71920e0db20e05196188383cc2380873c82067001327178459948882adc54415678650b3,0x471ca3c9b2952c2ee788e38cb976e1c7cbb1c7177006db871d2ec3381471860bd7071867020f30c2eee0f30c41c0044c338a071b85028eb70a041f22eee141f2,0x1801e4489388439671e87108e3d0e211d6e03a611d6e46e0b370e425de27020f32da9c084c]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 85 482 [0x4208f4fb76620a89985689335ff633a8cd986330a310ed986204cc2311459659b32a88afc0230a85102100461855a94e6a2]) (by decide+kernel)
def stopd6_5:=stops 40 [0x230c4465a8430002b5340818c004d2004011106202c64e8cd8404718cd84006b04127040122c460f1e21aa1e3c8310a079130c60f1e21881e08b44c3103c2913,0x607584014092544460161aa1a3223543462d433415f38c2060429230c0911a619a0238c3302cc300446b068c01122a1810044898600c0f308180124c82060541,0x208f8238c03014758c00c0e300c0674db00c0454db080090a4a8012446d340048ea34100124ca8302ac050]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 115 482 [0x7f968cc103d5840f3e0cd6906353445501e9c47ad407a715f88329881e8cd1983cf801e8ccda03cf88f0a86da20d79f70c079b34079b34079b344d23b3414127,0x7b70546603d39a03db99a01ecc0f5e040641ecc00f5e07ab0d440f461]) (by decide+kernel)
def stopd6_6:=stops 40 [0xedc01f98802235944600891c801140045940038891a04a002246820c04a002c4a0032448b065001122c1940a49ed18036448e3401e8ea801010040e004040123,0xcd057c02c41801c44890604011224103020089520819a0200b1040bd04012208180304c83000bf4489040c28601320c1420112241880a49ac103111804d088c,0x22a8d0400c05e53280102840224100506095042230015a9a062970089140d18022450346008916081a30044aa040d18026818d14b60c0052d120c19a00448304,0x1003019d46820060]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 88 494 [0x28153db94f676f83a541cd22bcaa1c6189a2414c05c2a0c6182e02e11860c6d0582e51b466153b4a6165886304232850c40823b04704854]) (by decide+kernel)
def stopd6_7:=stops 40 [0x4d60823e01122cd076401d5e0202009104180802250a004040102801010048820200532910411f040122080180a4a8030446d3400c0ea34100304c820c00c122,0x9b2b0722a3766161aa186ecc1ea376602b4f54d7305a843148f48c006851238123000ad44aa048c002b5343453472d8a6c02235a0046801066800a64e6080088,0x7808093245002024c9140080872063180e38d808a8e36c39431035c310306a9030b0d50860f14f52060e1b24011836420c04612130c0b930]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 151 501 [0xfec03ff8103ff85da07ef092d074ca40cde30a80fd625b4403ff91bbad01fec276081f9ccc2a03f9838c6a248c2b307f73407f300fde07eb0207e703f18ab074,0x35102763510276d0201c1006014c7c9b080705437b5083358604019a040182a2088c88c2a20e990c07ff0d41707fb34402d03fb840b83f98301]) (by decide+kernel)
def stopd6_8:=stops 40 [0x1433cc3100a108b44c3100a11489c0080842461060c11c62180a3ac60860719005d0cbe8c0ab049b65584d408524639a1881ae3f63011c6b863038c20c055922,0x48c2043923ca0042471b93922ec20c4923e49066a236c3100bf08b44c3100bf14898488a19564050c22ccb0c4050cd32028622a6db929014336c80a18a32c310,0x24491561224851d6121121495124424265c62488d9242911971891724090459961881234c8121465f80848e3341090a]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 86 514 [0x18c296e752dc0456f6ed198159b4668b70ecc4208c63457e011b428810802302b4afd7e588dcb1a88dcb0c422bf8f0a88db4]) (by decide+kernel)
def stopd6_9:=stops 40 [0x6088e3203181864063038e00460718460286750b20c0674db083180cea4611808a8a42d808aa236da301153ac20c6022a9184602f2292368c05e4e334908c0f3,0x71982236580a4465c6605c9060116658620c0d320c051964180a3ad80459564180459d6188303cd8090957e023038cd04602923344181e669a3038c63044618c,0x62d8166c0f2451d63181e49c6962c0bb3c76028eb1878ec0e30916055848b014758484c05254c1109099]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 221 500 [0xfde07eb0a9fd91d00833095c88415810d8417867082b03f190399fd46d1390209c1046081f0841046082331f25108207c814963740206c0d7e2cc6bf115f85b7,0x6c610ae0217c10b60857057e20d842981fcc8081f179203f99236040f8213c18298f92f24212c04159039020ec10860847084158d820721086083f041d820dc0,0x6082720afc2a04118410a61a8231f204279a2086f33a5f221b2904398021bc20086b31f221b29042bb6304be4410c6021ac10ce08630104610842d957e03fb90,0x88731f295e263e4220c863e44043d934087f06c087b263e45fd4545fc0d810be08770106]) (by decide+kernel)
def stopd6_10:=stops 40 [0x7d980a3ae1301475b072f1475b96b014759e5b014758c3cb6071b072b2ad80a19d32c63019d38d2cd8172e52c0ab4dd18c0e36022a28cb6022a28eb18c0454e3,0xa290048190180912061051480248c20a28238e0041450491c008091207002100481c008401247002021f948e004046969140080867d22801010cfa461011109c,0x6820488248fc060471f808091207e021004819a08401045a87e021004919a084010a50fc040426e9178080821d2208091110a06106028c8941083014648420]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 190 546 [0xa21da66d1275a57e37935f8de489bc9137920a4fd081c9b360bf8de4b7e899c4235fc50244de494368d884fc0db77239720c6e5ca1eb7e8ce1b115bf5fc49ba9,0xc1221d975f23d2a8813f40a3025d365509f4d8146308c9f43225a3b06308cea1504fb2c230129d0c791d82457b2ca151027621d9d68ec122bd972c409d85445b,0x4787c62688441657]) (by decide+kernel)
def stopd6_11:=stops 40 [0x1810459c610805e8240c206200822d43200a31b2103100429430c4012244c2100bd0491840c0822d230c41a0240c3106809232008484cb080937ce33412208e3,0xc70d9d012208e33cd091047584d01220923731145584044a229232e7145594e840489030910488cb0c402f412061880208b40c8024e132c86204698620085206,0x11868512c454846586a94dc6446a848d491228123523d0852446b040d1a47a0c8c3428915091938d122a1232719ea28a40884d71452088d7145444b908]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 138 516 [0x2d06f1694b692da2037cb48378ed9c46e504398d882c1086f57e3c227c2686c1086b57e3c227cd1044f8362410ce96010c623c0227c8da0227cd0227cd05c105,0xdf48455920404558ea1b08a706c229c6c226c0112e00893054402cb5f8114616821dd5fb3b228f199bc4d0228c1]) (by decide+kernel)
def stopd6_12:=stops 40 [0xc42322454a7d395a1ce1883412141c834253334310682be818620d057d23202be242658620d022d070c41a094a0e188341483ba0c41a20e1880909ae4094c9d,0x7c51911ab19ccd11aba024511ae13442448b628c88f53cf0c40d72034e3b66b908c15a6a908c2d66a908c15a8915201163b66786203b66b97486206b862118d5,0x328a47b068922e430fe8238c66c915624e10248e34e904558cd8200658cd8200910a0c24e08e34e70912bf442446b074c2446f688488d]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 98 551 [0x116e84b70a90ba08319b46610ba15100b94c36eba9a14329b9ea036831093441b1210115e46c5861b68115e689f8115e68115e0af8b2bf2c29ee186c]) (by decide+kernel)
def stopd6_13:=stops 40 [0xf30c406f4d70c69e5b84d801c6d180048f80ef3000fc0c60e1e2181183c4318586a863001622ba8d3441ea18b7621ce1858cb529f3d12cca7c73cb30d48954f2,0x1810dc9c78815038cb0054b11400a8d44fc800941d6a090a3ac109c8a3ae00250010b11f04a0eb5150e1f4a28123ac1501393ac50543238c5054006491865048,0x3100541030d4091c700302008186735006b06a048eb14164d8e33553532cc494d4cb5a46a65b0a6a7596a]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 89 556 [0x378b6ab76ba4408ed98d4166841884844b668df1e934f71063de80a1bf4d9485660cc4aa944b69a7a33048db3120b1936cc0de15133]) (by decide+kernel)
def stopd6_14:=stops 40 [0xb0c3091c61f61811c61811ab9c61aa1c3c8302a87906a84ae7906225a879060037e69860550d30c7a748f40c1a348f40c1365986e0542718605c0e30c13600d3,0x471862e72cc3121471860bd24718605d0e35c1891e62ca1811a69e21811c629a9de5a861bf2cca7430238c3020d13c430678238e006047186049da71862428e,0x1360281974191238c5040323b540c92c50403240cb6c50403248c50590669c6e72282c8e30c546e6e71862dd0471862a3]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 137 557 [0xc283328854cc5bf4b1950cc42281659d46fc19854760465a4854af8856e1402340a5b396d106210d442040ec230405102134447e191f8cc4d059d7c495043147,0x2d6084202b396150630]) (by decide+kernel)
def stopd6_15:=stops 40 [0x1232e000247588f922ac0122df36c96410032d3cc11566b350e1f528012148502a828cba848ba09b0028cb081a048eb0dda048eb01406fccb0552819613740ab,0xf21e2e7e60722a1366071b262a1c364118a86c878b6583915c4e7a60f5c46160e454c15293ba0c16a352d82b4f5c435260f5d054a5b39dfa2cd3d447c11d7000,0x7898247c8230985212613123e026cc17388c1c3c71023078e230b0f50f104a8f9304851d61ba6091]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 82 557 [0x4a38046d9051485408db04741652cc23a3a8841514b0de18810cc0a819882a330a8cc32dd6b04215babc238657c42]) (by decide+kernel)
def stopd6_16:=stops 40 [0x2ad704d8a32cb27baa3f0f5496cab8048719613750ba09b1438cb163a84e8538c2471982428e9186091d21026091f261d0c91f2e826091f26b660b530482b4f9,0xa48d3ec51560828c40a4a4d020a3109882e81462129d40828c426219e13655f809b2ae004d95613619a28cb18b09b2cd3e426c51d61364b65584d88146584df4,0x2c43e48f92c2090a4a4d161049313d71048f92dd04124a4b6a1049312c0950a4a4b02e8a92935d828cf505d828c52526810518]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 53 566 [0x1bf3a8810df86b675f51e2d6084b5b446b3a8ccaa1bca55116e334ce3820]) (by decide+kernel)
def stopd6_17:=stops 40 [0x6451562f748b617b1808e37451dcb0214f149496d008524668a9c11c65da4851d65bb121494975922e8964915668b12149196189247c9eb92147596242662929,0x77341e8559ae8a2afa1ae9565de70ba045de5d177ba597d8817438c61211938cf6c90a3ad7091921485ba4922ed70c5923cdd1c9176b93f491b6b820461248cf,0x4123dd3e5d3c9166103d091d7a890a3ac9744123af5742475877d22d83bc10a3ac3bc60238dd34]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 46 567 [0x2742459abcea3bc4198240957d28f6621bf4fd9b4475198cda0756f2e5]) (by decide+kernel)
def stopd6_18:=stops 40 [0x10dd147586e8bc8a3acd24374bb0810dd147586e96f97610230374e308133d2ec774d7c41e3e04123ae00824758c1922ac60c4123ac20460824918c0dd104929,0x10f923ac87c4ac9b08121f2eccfc90a3accfc61238dd5490a3add4c90a3ac377b121494c00dd24758c33d2475ba8922cc91ee8a3ac37450959d6303744aceb16,0x8124eb271a7f9214758408918a3ac20460919c610219a28eb3410219a798408c0cd38dd5c91770090999d62c2304cceb08113314758408c13338c6]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 120 568 [0x367242bbb227e082cdfd90a348da32b7e5028094622b3282cc2368dfdbb7e51bf685167df9c6229c61836e5116fdff7f6e1185028808c362330a24d02345361b,0x4fc0adfa4ceca02a4965a27e1b66dfa66f74b]) (by decide+kernel)
def stopd6_19:=stops 40 [0x22e4d243349b5092428eb75f2428eb75d2428eb0815071475840a828a3ac90a2df32d40c9172a0648bb5012428cb75b245df808124719a0812429238010248e3,0x2ac58433451967723d9dc9226c62c90a38c62dd9c91c63164851d63163091c6316a1a48e32932428eb1852648eb1612932ec62d42c91e449d94ab763245dbb09,0x1892428e91831248e976b189247c8c49214758c1892475a88946923e0624a3491f03143c91d62c24be5dc02419a75bb492]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 91 570 [0x198499866ea4b306fc092f0cc137e04978598cdbf041256361256a6cc45b8bfb7ecc6fc578cdbf2d32dc78e4bf4fd9899a572dfb30249c1246091b048b8242c5,0xb719872dc5fc66122e4125e68cc24cc01256]) (by decide+kernel)
def stopd6_20:=stops 40 [0xa3addbc9177007e491d70067c91d7012dc91d700925a9d70048c91d6eda48ab5152428eb25f2428eb184be48eb25f247be758918a12b32c97c4acbb5131848e3,0xc51d619e5ce559b08a2afc1b095701dd4ab8008f84eb244a228eb7732428ebd04851c7a090a3ac3a490a3ad46490a38d46490a3addc490a3ac34c90a3ad45c90,0x1dd51d28c77546cb377b14559f2821475e8200852065e3a010a48c11f18a3ac10748e58a48f4020e91491bbc9b18a3adddcd8]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 58 588 [0x229a686f969028f1bf688437e18adc8fd0c6fdbf03fd38d2318d9b4693f4964886c0b6f1da2]) (by decide+kernel)
def stop_d_6:=((((stopd6_0++stopd6_1)++(stopd6_2++(stopd6_3++stopd6_4)))++((stopd6_5++stopd6_6)++(stopd6_7++(stopd6_8++stopd6_9))))++(((stopd6_10++stopd6_11)++(stopd6_12++(stopd6_13++stopd6_14)))++((stopd6_15++(stopd6_16++stopd6_17))++(stopd6_18++(stopd6_19++stopd6_20)))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 (LA stopl6_3 stopl6_4))) (LA (LA stopl6_5 stopl6_6) (LA stopl6_7 (LA stopl6_8 stopl6_9)))) (LA (LA (LA stopl6_10 stopl6_11) (LA stopl6_12 (LA stopl6_13 stopl6_14))) (LA (LA stopl6_15 (LA stopl6_16 stopl6_17)) (LA stopl6_18 (LA stopl6_19 stopl6_20)))))
def stop_x_6:=toC256 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:840=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 466 466 840 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=840) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x19f730a0869e7b0a167b26143cd0141029392820224f941d0a084e4c14107ca028a8f840515084e260499768024c41f20903e1494a06c70f90481b1f2d8224bd,0x4c3c79a01078527220f0449f283a083c9c981078f940a841e4e1c201475b8405c27d8e3b8407db8985db84020f91777080f9117285da0ec50f9985051f730a08,0x98521fc22e78bb41d8f1f28211e3e8f1b297730f0a3ee60819e3ee60869e3cf61e2cf6]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 325 469 [0xa02885a5bad6cd4b3681186c11b66a59934214d0412dc12067f3a2831814524c4cd0bd9e149c718c496414330d96ed120420c4ed108662423311ac0351d34f68,0xa110c24e46d3bf4538c0385323289c413a28be481520a14656853bf49d7892a1a8507bf61e5ac904205cfefc2aa4dae12031d7da1475f0c57b42a0b4faf87bc,0x16e15b192381533521c13352011ac6d0632234020af0a2b9cc4680a2e52a2343319f536e3510cea33ea46a0ab74331646c0c88271a02fda4c618569df9df8718,0x5236724efdc19e743392d39e1fd2c2c9b1]) (by decide+kernel)
def stopd7_1:=stops 40 [0x8041ea190503dc01309c3ee813097ec8984b70c4c25b806c1127ea064d8f50c81b1ea4c2d8bd3000bd400151f88001c1c9d000891c7f6c885ba088a8fc3090bd,0x891c7e872a0307ea03021e7e8e4982f4724c0e3f4bcc017600264bb400091f40040449fa090503ad050107ea06420f50c8051ee181203cc305296e18634b70c,0x80c0a3f5018387c824060f99860bd301125ea030707272090181c9c98]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 309 497 [0x97ba166d35af71a822d62f7056b04142047ee8106340231d081008c638a66cf17bb4f22689a148e84e7028cf5834b220768842103710e9433041772191c47512,0x3532226a6440820ed023018c316b1a9ac1422d7d8e98f91038c408a2d618bbfd6330c41b9ac1a71e25ee846b453be06c6a0462418277c11ac08c375ac463e478,0x1ac41ca189a1b8beca03a3a880a0eb197939cdd073d9c2b3f5936b652a2681c28c0a146084181d4729ce9c99cf19e031da]) (by decide+kernel)
def stopd7_2:=stops 40 [0xe621381171c5fa0ec38fd048050e4ac2647177b0716e2022471fa1cb30bf0e54020fd4bb1c5fa01631c7ea08438fe1c93838fb0439238fb0e51c92fc72443cbf,0x2f75182f502a387c8240a8f9541125eaa3392f462054213c40a841c4e012054213840a8bdc4278a8ce441f883a2a3f15080893f5017a883f5007988389c02401,0x4d440449f28041f39f2090741094f4101127e8877d2f49750083f4c05697a6041c3e4118107c880ad]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 213 508 [0xda167cddb597795a9a7b66209b11a9ded1de21a88debbf1234bd4831a2ad651739c6b1f3f5b2d28048a0de20231123137106145df8b1a8e118a3b468da3c6185,0x136218cde6c36150d8b8d44550dda229b437a0418843432330a8378620cb9102686547f8c51d11ed0629e9b83310a8e0b6b21b68ef65650cac8808d99b378ef0,0x1a1b04240832d222a88]) (by decide+kernel)
def stopd7_3:=stops 40 [0x20840449f220224294fd9820224dd9820224fd13b1028fd13b10b0f53427620f513b1070f913b0420f98c3ea01028e29391028e1127c926a0107ca0135102939,0x13042328260810347504c1021a8aec4130422a82608148ecc1014a6ea0102067ea01021a7aec4020f54031a20525a8041279fa2022451fae840449fa20e0449f,0x202f3107ca0f420f9048040a4a46024021294020264f9402091f28041c0a54641201014a8ca01014a49e8ea010282951d4020e052a7282608388c824]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 213 514 [0x3a86f358d4371023dc36b586e6f146b689a20dc46b2630dd6b0c08c102685686c310836081345ada6b68841b1a84d13446b106211b0c15ac6a235868406cd61c,0x4080e0ccc824a64880e1c76e0946d1021bc35850d080db4d64c61511b1a88ffe20cb956eef04370cd60466b281b872a86e2]) (by decide+kernel)
def stopd7_4:=stops 40 [0xa3ee609a8819f626a21a59cc13510d3cf609a967b2609a9e730f9cbb4022e20fd0cf4020fd523105ea0a420fcf08041fa21484bd808041fa2147cbd1834020fd,0x89b165045d9a13b0479a5e8f622e28e5d8a39b29773051c51f73040c51cfb9821a28e79ec1472cf64c1473cc93500a3ac93661762ee49a80f91171352ee609a8,0xd82ca4b8b28a27c595612e684ec51ee707fc9b165384d8b29c2ec4ec10a3ac10ff9362ca0]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 225 516 [0xa3ee51a028a4d35a4296c8b5861577e1884055ac335a688d877ed023afb418ebe530c971051f712394d0a21695f40900c73186c36d134cf8d4420deb86142a1b,0x3ce30c40d7c25c41ae3d7b8d441512688e3124608948f68816b04e16521502d124a65a2af85442532833589f853588451b6d219ee9b69008f580c6b5a0112bc0,0x25851a2]) (by decide+kernel)
def stopd7_5:=stops 40 [0x63440cefd831a5bec9831a7bcc24f2ffb04497bd822451fae822451de0822451d61a23e825252ecc0448529fb31b0449fa9823f89df6147ec61ff2745952fc9f,0x30e1e7b014c3cf608196fb262c35f608696f30bccbb981325d824020675ec4028f7d80901e7b100819ef30e0529f7b0294b740d8434f5d881b1eb3063451df30,0x1b0516fb130cb7d870b3d808b3d8b097d8b0b7d830b7d808bbd9]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 325 526 [0x6b4081ae89b811d7c3063afb4288631b6261282d3dfc9af846aa4957b0a811b4e8c104d614d2082163c14b1020225b26da21349651d60a386b68211e50c40d7c,0x9ff208dc6a14408126b2093862008c0630c5ad91904516b05dfeb18ea3e8e3ce35ee813589144c640d9ac63a8fa355a4a35ee8446e2b58810a30d77dd021b884,0x51e27928a8a790e8b04965822aa48284de84a9cc8621a892732d0a9188960118896736885764a21b4844b12be852da046257240759bca6b46eafaffaaf2c41af,0x119ac161d89d9620d7d0a9046e31cb]) (by decide+kernel)
def stopd7_6:=stops 40 [0x2613e98e3fccf45d829828eb180a61d73091760a60819d730434e1e60a60869e731dfc434f34c59821a79cc12510d3d665210d3da619a8869ed30494bd9948be,0x475a00991333e50121475a0242567da02419a7da0242667c821ab14759a08f648294bb0990a52ec45c294bf4060e052a7280c1279faf023dcc0ab276605597b0,0x68264bb1813255bc584c976132f125dbc384c976132f0a5d84ca64976f061325da00991]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 390 534 [0x1cc18adc4338433a5eb37a134af88044af682d0467115f109accb0a884d663f681106692e2087f024ba0c08fdc125d00c61f0976810fe04d10143f2e20287e5c,0x476ce46a1ee8b595e9ee1de88746e20e77a350b2e2108021bc1f970222c2bc0f82b52110e25c2a24215843da5eb37a134af8111610043580221d2c2d2411cc02,0x84bda5b820b1f599ac229c01146089f1d3b1c226c8225dac8f91407211268e91b90c446e8dbb4fbd8e02a5b38447abfcf15e35731e111e55f4189a0a3ffb4429,0x1176d69b191c19103ac46db391bf0c468eb632d10116e80e508dcad6116613f6fda6b08af2d1d688d6d04a78af05a3672df89a06822ac77eb5890285ac46a40d,0x11960231cd13f48230c80db7e022117e03f4835b8329f8df95440]) (by decide+kernel)
def stopd7_7:=stops 40 [0xfc9fa2ce0900a4ac108b8a3ac12011714958252914758241d85252090421495867824075f80480eb340900a4ac12939760900699f3001203ac264515613338bb,0x8bb3420a08f31051808e34022e4027ea014f2f5008bf63f7420847bc24cb2ff420147ba0ed08fd7910f52fd007a8a3bde3c7f401a628fd403825bbc68ff0100,0x2e3144f88285596a20b48b6f020a5b9a105147b9a7420a7bc01052dcb8ce17620a0851d65c6]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 314 563 [0x77b3682977e0918b594f054befc163101b044b1a35ac9614f045564da1a9ac480442042bd963c6d0acba1932d1631c75a546284b6488a22885d7dfeb028089fa,0x831834e3c48dbcb31d1bcf86075ae446b01134103eb4d03e22b87e5c28da4787182968443ad177facf8fbf42d605d63463d474efc8744f8b3135f7e071a23d45,0xc8f0d84b84b8cc0a310cc38c8f15b058c970a893410634718674948f05a3348a84150a368abed0a144a57cda0a1e7277e0f04a8fac3bf1992ba0471c7f242c76,0x10c657]) (by decide+kernel)
def stopd7_8:=stops 40 [0xb1f4a9b1e3e8a2a6c7d0b4aa2df12a2dd42a2f410dcbe3af1027c79a87c70f904a1f1f218be4b70df7c28ed042da28eb04a565da668fee841451de2a2e8414f7,0x2df11e2cf1142cf12c2df10c2df1022ef1363879e204d8f3c4d8f1e788a363cf10dc96f885a4b750d8e1f2094363e5b09c97aa1b1e3e54146c7caa6c70fa04a9,0x62145be24cf2df11c2cf1022cf10e2df144]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 314 576 [0xc8fac8fc40baf20cc665b8046319b416c975eda14663ed33c9b32c77d64aa3369ad2a1b1a8cc4150de3c32f519a54664b10202919b42bcb28f3e828e16f5c15b,0x886364a21b48435346690086f1011898c9111b8ed4d19a1066216831c74149609ed9881279202d3d82099cb36d14796d3db4413336cda218e3cb102ebc833966,0x11b496089acb396031b340c94a292d919456608aff2082d19a12a8123513347b18e84206e28129a0b32a19f3d7c4fe5054493f9047b288960118896736]) (by decide+kernel)
def stopd7_9:=stops 40 [0x1ea68b363d4b36387c9604d8f92cd871fa59b1e3e5c362ecb146c7c849b62ec10dcb63ac5a5b1c3cc10b4b63cc5a5b3ca9e6f262d2d8f31696c78f316928d8f3,0xdc3e1475b87c5c27d8e3b87c7d942012ec11548a3ad34c7b242a65d861532dcc562f4c3e387c8230f8f9a4d8be4d11ffd362ec13614758c04d8eb6c48bb2cd96,0x2a0f8eb0c09f1e6a193e3d43287c7ac27c78fa2013c5d9e52d2e]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 297 586 [0xa92c46b3a88d82204151e0949a210b182669131a88d8353466abe8110311826e39154b466a5ebe20412652414714596894ca972881082662bb466a5ca204147,0x8f2aafa05a23ffa8e196ba0d5ed09d478644235b5436d1e3018e865642325da0b48e810285671cbd60cc96111b4289988e6246099ad6d17b82692c17a17b899f,0x3d4666b4a86c6a40120cc2a1fe8aa330104cc3828e75198810cc108cde691020a3a4ce11d7f9c971e39]) (by decide+kernel)
def stopd7_10:=stops 40 [0xaf8f516704f852560880451d6094c451d619e09f1d7e013e3acd027c292b04a5e5dc004f8eb7c4851d61baf891f268b3e149a9604f8525268b027c98807c48fa,0xc41f60024d91e61824cb30c0024cf3501265da8001267dc4093107580881267580093487d049a226c80499364024cbb080024cfa3431dcd0c516ef8704b73435,0x541265daa093107d849886c7d84986a9755824cbaac1265d96093107c980932e4c0499760024]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 234 571 [0xc40a15849fa5eb066351049d84d1332a8cd6a35047d8db4d612c08f712c4081849360814192d142d25ea332a96ea3eb961892b35a196d16b1a8846c66351470,0xfd96880eb5100880b30e187ec8204a19985442477d346a68cd04a1866d0fd949a2046675108312d4482a22a88415184940127e692c1123966151023dc46db48f,0xb2f4119a59ba21987ecb3104a19a20]) (by decide+kernel)
def stopd7_11:=stops 40 [0xc31028799028b0d3205161e6129143c820d1966688143ce0042879802888da0800a2c4c8d040051320800a584c820c0051320800a324c82060051322272820f9,0x2890f900519244c83002891325000a244ea900287d068942e439ca083e4244a176121143ea314446cc6285c90281166d90129286d862050d3205051b6e881436,0x3000a1f21a2143cc80ca1761be5041f268554a1e2694ccb3845121f4515243eab14487d18]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 332 593 [0xf6811a065c100c68315e204e318510813418e9a05b269851a126d03a4d1061514c1062421a880b4e9e2059882dd22bc435298621609422888668a6220129a20c,0x471d09a14133688042dbb48f95fa1a29420e71afc4a9a10513100742a68987008d0c8cb451f0484416e8a57c45fe511f08d0c64b454c6a20b728208cc432dd0a,0x245310acfd6266812dc42a267e440810416e24d1cb44732dda81229a40840cd354b7028d35449a333a891542a2a94f696e0]) (by decide+kernel)
def stopd7_12:=stops 40 [0x8c9330c5f650f300506bcfa28c9b1e618a363cc5a40143cf10028798028a8fa505051f6a06f4a1f6a0a083e5414a07da828c8f30ca0a1e6180141c99062838f3,0x618a663cc31458698628b0f30c10a50f30c30a1e6188002889ca0c00a26418014dc99062940f30c20e50f30c00a2c44c30028b1330c10a00a22618a323cc3002,0xd2802cc6940323cc4940143e469401765190469e618a0a3cdd062879860bd2879862820f35c18a1e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 423 604 [0x62085b655ed102168cd7383ac0a21ce8b34024711267ad1b1330d9b181cedb8a67ad1b2bed0e1925c2a04a78cc1344ce436a9d7d0840a133923a4020a988523a,0x85248abc80b4b209b662103ad9b4a6551053916415ac23a43515bb53414a8568d1df040a44923a91d71d1094050420668aa1c72d0a0c7420cc42d0238e8433cd,0x48a09b6614c35b30c8f82856644213c914331078edd53362792086a47c2a4d12542cc68ef821a8829885124420c40c6210a96e80b6e18832989cc911c751f280,0x29d39ac6a2782a7885ea5081c322f428fa17a94191f47ad532ad4a654e2ed2268d19ad34578608501b8c5d643115468d2f8e99ac2aa457a4]) (by decide+kernel)
def stopd7_13:=stops 40 [0x50db00504b4fa287d65d88f942ec0141993e80141953e80089943e8a542e8014a87d00287d2798d3802879946420f30050f05926224a00a324c690028c932,0x1565041f2585aca084c4b6a2821312c5151f258a2a109c8d18e26cc140ad3e43c4c143e4c146c7c9828a8f92c60a1f20068c9b0ab0050f9003465d80284c66dc,0xf2e3d943672ecd0fb943c8b76287c97e942e8a04aac3ccb0d1966682eca1e658a0858989a2c504262]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 317 616 [0x51d0d74822af2cda2c66b0a9bfa4d14540d022126074a9a1e357d6207142660af042f328424d120c40a0f296a97688425da1534475223d6557b4419d1c72abc,0xb40226da0754c041048102f0a61b046d9a691f404e38451d9e184d9db8088151d2a20420740d19ad34578a9a2fd4d0270c240cc4151018e8a13d966819a3a881,0x2a836e9024750daa6d105409d320c09cf2009d308120974d0273c0842120c42692ed2984e59a8420d89026b09b4141]) (by decide+kernel)
def stopd7_14:=stops 40 [0xc94107c945352ec60ca1763065041f69aa20bb16b2812a79ea0852879ea285fe798d694107c943ed107d0b4941079e22820f3281aa20f8ac50994fa17bac50fa,0xa0a167a21143cf442287d874942ec3a61143ec77ca1764ce50bb287de5d0d1ce2cca446b1a32912aca0e0966686b4a1e6507e4bb19f285dd22820fa1a3105d85,0x20e09b20e0bb3411c1e652a11c1e611c003e8a0a7977d8a0a79f708a0e59e7]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 284 578 [0x13be68908325c1a8422dc4424d24ba3620276c08272cd122a813ae4809d3081013ae122a96e352dc10654a422dc423322866205b7414c4a6350d40826352982,0xffcea4c34a136cd11ebf106b01efdd79106c8e1899b410eebcb44848277c0204e1a03909531cda0b40f19a903a0c414e98626884d25c40826608108b704209cf,0xa032027fc0827ec13ee009f33443cb213de695f8f2c8d409eb05477ba8876550279cd11cd4736b9b4457e13c6a6d2bf54fb761a4a75]) (by decide+kernel)
def stopd7_15:=stops 40 [0xfb1777000fb700281d6e00323cc3382cc3382ec3380079867000fb70a0bb70a001f6e22083adc0088758beb82adc241475b80090fa7011a5d847028eb70889b,0x5d947b82ec5dca3dc1f6e1e6cbb799705d8e38bb97652a2ee5d96177707cb81972ec5ddc0cb9f6e130a3adc182e5c182edc001475b8005c26d8e3b8006db8002,0x1c562ecb381475b80952ecd16707994a967079967020f970776]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 317 641 [0x454c52804a0ce3c64e9305caefb4110547620409441f8c4520990c6691823b067d1884525d10fc850acc4e33aa89a146655fa8cc6a0a224940b1b448bf0c2954,0x1449672351081110c8d46565344cd6a14681446086655199544046351989232630661450248ca99a5fc88c6a2c6814c60866d51118495ab6323d83a442a04fd1,0x6d428d6a14ea169208105fd0999164804626f22803f676e26f25ac864592189a204d1054e6810a23587180c6bf96b27368808c6a21bf028614123d6441508199,0x3aa21]) (by decide+kernel)
def stopd7_16:=stops 40 [0x60079327108ab701a65db80872edc25c976e0a34bb702051d6e3a083adc080953ef5382ef538107db8107767d9deb82ecef5c083edc2a2edc2a107db810d8fb,0x13c5d848478fa3c3b65dc63c88d98c78b9207822cdb2025278db0c40f1a640f0a36dd103c6d862078f33440f1e61021cf1e400f22368d040079320800f584c82,0x211e487d563c90fa307921f21801e489928007922741a278b90e71078f909]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 282 646 [0xa5f20c6614b60c12dd491251ca40b32dc1224892926dc1026684189a26814a6108143f2954821062111982fe52c89a43f215109a20665348240cda3300a5714,0x22e3481191a0a73205a20408aa20a73154d8d0882add1cc95e42a2186253b85378029ac14ce47308e14c61a991882229945517f272455e50999ac43df17f108,0x66d1023a8903310ed062689021f191630a887c65aa0954100a7b0d18d483250831053d883253c68029dc5465523f6814ee20c91]) (by decide+kernel)
def stopd7_17:=stops 40 [0xed40de9e3ed4083c7ca8a078fb5020e78fb50c8f1e6a00323c99865078f30ca001e4cc3003c39325000f0e4e831e1c79980078f90d10f1e640678bb0df1078f9,0xa78f30c20f1e6b831e3cc3663c79862000f226b83003c99ca0c00f2641801edc9906a078f30c20e78f364d8f1e619b1e3cf1003c79805478fa507851f6e941e3,0x2de00f1f750f17402a1e3e8c0401e3ec69c01e3cc9a401e3ec01e0f53e831e1479ba0c78f30c17]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 252 642 [0x9a353466947e04c106620a1f28664310a0a1b5b894332510a09909708ed40a23f2a123a51f8621a814fe0482a26814fe23b410a88ad1c5913440c7e5510a4cb4,0x30c18fd0818f6599d40a3308481340a2f22a88ea2040541842d2dc289c810543adc15c134771d210a83054181a418f64288ccc23f10c7b2cc451c452e810b466,0x447b281010a8747e0864723d950cc9544091ec91c0dc919b5053b820690a370a8fc51ecb]) (by decide+kernel)
def stopd7_18:=stops 40 [0x3c79bce8f66ce78bb2dd8f1f2682ecf1e668b083c9896d420f2625951e3e4b2a1079394c783d4fa30782b4f90f13078f930d8f1f26151e3e4b183c7cf60078fb,0x423b9879f2f489d517a180243d853cf1770872cf1e7a0f167a211e3cf4423c7d8749e2ec3a611e3ec77cf1762de3be78fb2673c5d9339e0f53ec5bc41e3e7108,0xcd842dc20938238c2093803d82002053da324446ec6485e804888de680121dcf]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 220 674 [0x951a4338e096e08c9d20723884d0380a19885bec686a2691bc867bcea20419d1a108447e9008c6f2d51092a296e534141444cc4098205333a89a4c724b52a369,0x302b4afc63028144d19b5449a23a8908ea20c4151028f2c10276d10331106cbc61906caa7dbc4920c1b28b2942865b988d9d3c8f06c8a632dc64e90d8225b923,0x8c306]) (by decide+kernel)
def stopd7_19:=stops 40 [0x84087887b400910e708300444982060111362021e4f841632f4242487b04049052461001c489904040122640052521ec129003d8202dc798401b8f60b50800f6,0xf60c0111ae180223dc3340073840c080266103503dc2061073dc30a496e1800a49ee1002c1c8b040c00726c10c003f0246215e42204599e1884435c8441467,0x3400c8e7081851eee82063dc32225c3222dc31025c33429c3342dc2060479840c]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 331 675 [0x2e506e876262a268153e42b43792d02a7c8668702511e2855390370c0a9b340a9b09062299b3a884d19884082a333a8523b5443b12971a88afd02cea2043b688,0x66156e6a0ab32a72155e04155e51f016478c7170a88a618155604d12a6269ee9a210647853420aa30134332999f0aa700551915fb443db206e877246a2040dc7,0x340adb34481681056b90540acb0277c02b4c056785c161596a795fa0ac70e5c9b25a02b0c192d0055d817078e97502109055f90254c47ba0a8cd035082aed1e2,0x689021015a61a6844b0148170457c2b3c20adf056190540ac3]) (by decide+kernel)
def stopd7_20:=stops 40 [0x6d001c3ac76401761007a3e820200292b040111b6d01003acd04040133083010048c0302ec200247d040540eb08080504ac88c7d00292b0d7223005e806488d7,0x26c11400389d0404a00274a000a49fc114323d822800c93608194004da300446ec6005eb40045275b415f0075c00800d7801001ee1000969ec1047cb7007111b,0x2326c7b1db802f8262007b280088de500111fc11400589b1a08a0026c11400b09b0418a00]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 337 682 [0x7582b1c5042c1c160611090242bfc057d80af7057982b9c0250463a91a441502bbc15102da08815d60638573828b69ec10c0ae320a882b8c18535a10a609020c,0x44534163e109021102c3c0b30aff015a616015f61a8159e2bd40af709a210159619b466a3805798302c6c162e00b0b08409ca904082c4ccc02c3c161600aef05,0x16560b270074164659f0adf1521025502b6c6b420840163e0a815ee1344202b5c3300b1b08113c687773b2e058b84a9a5416058986a3301038d44200b1f06213,0x974087d4b6688e130b4b07c2d1c192d07da20b3b059b816715c15e1c0b2f059580f885a1803e225d2802cfc16660b3b0166e0b330164e152e01f02cbc07d25d2,0x82]) (by decide+kernel)
def stopd7_21:=stops 40 [0x40bd007b0601b8f6081801c4c82060401320818005fa64103050804c97040c013608180664d830a496c1030a49ec1800a49ec103001494d8300446f006c88de,0x23400c926081420192640023511bc18022358300447b040c01122c10300449b13586007b040c0052d260819a00498206680136341001ec10310008b04006d27b,0x45600be09a801ec5802237820201412a0834e00f6084d200fe202924f00444f10002926f04223007e006488d60801922458]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 349 712 [0xb982dbc16d60b6709a05b197999682d7c5502d6c842d5c191f17991298d40b53082d4c24188a608409a07ca18eb444b1530c4169e0a89a139605a3a3f100f894,0x34417160cf402e1c83e05c19a21701682dfcd0508b416f64d058282dac2bcc824150cf49616a610f8d44d058ec170b6711f68ce58268ee3a0b770544805a0585,0x2948904750465a44194e5c49d99040906ba9a202ddc16e61020658c7e08a20f805cd802e5c1726412c2a202e0c205bf9a05b782d7c16ae1152c105c79a4b1531,0x277b5067c3e192d03506210f8622385d19a4b422c76951340b5320437d423502d4d1fa17a882d2c173e04169e04401f286ba0845368]) (by decide+kernel)
def stopd7_22:=stops 40 [0x4c820c040122080181f4002fd11b4682000bf4c82000bfb09904143007d05080446d040a100b13234102840264102840584c820c0a1009904006067d001088de,0x180126801001ad002003d82002993d8208f803d801c446d040071123411a0038951a0800e2641076401f4101001495020088da080802246823404012a3410100,0x1e02003d8d040089163410800458d0400296931a08d0024c109b4b634109b4f608009b4f60802c224582340161260800aacf60830022458234]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 340 745 [0xb8510a9dd8ac624b441f222eca0cd2f42850a9d23114ea748284ba816881026a88765509f4a769a00e220149f890453481344080b4d102cb440e34854412c10,0xa185169d8268d9bad208df425aae8608541a735101188102a68a1510d4219b4608258b1db41737d412d575a0b80c60f18d439d5a8876446150ef4a1505a88c4,0xa3508108a105a682d05d0544f510cb8276d05c2a242cea20d71a30a871851b408c18c48665a334147af45068c5bb25d10f8a9710819ace8621e354c3e0578c97,0x1a0b68b1aa69a0b933]) (by decide+kernel)
def stopd7_23:=stops 40 [0x8022470246007e1a28fc00d14be200111bc0052d119cd00223382340040a930468008a52a08d057c025410022588b046801624c10a6c01ec10ab4b60855a00f6,0xf908602b4f50860fc4f5206071ba10c2c1c8a984d91c7e843015a39351bb305e8431b8f508609bcf51510800f62970088dc8c0111b91802237820045b916091,0x1290e3d8c222748182748182f5a182b4218587a9a0860f50862c1ea106183d4218387c84046]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 315 765 [0x3a085426534b3e5039d2a10c39d8fd13123726f522620fb43bda64c16b9eea10c40b7a8858c6a221a93a32a87fa181188bdc8804726445043b0a82d00b04d1a8,0xaf7447b041b0118e9134370a82118c6d0b1c239465de815139281410a8911912115313208a35101beb41039d59f73d01477ae7ac7a2d528f5020c45311567ca7,0x6461822018c28519c60814836201188dcfb8209411ee08932720aa3046a441b04d298d41768718140a219c15872214da1442e05685036d0d8]) (by decide+kernel)
def stopd7_24:=stops 40 [0x38d720b071af0020e35c21f996e40e0e36c8021c6d8418087246c071761ca409f343765b861bb2dc6ed60e35c30dd8e3dc6ef716e18716e1021c71ec9ae38b7,0xdc10e88a3acd021d13cc684e17608684bb2d1911ba5880d09ba58422374b10106e966820ed2c4565ef80898f6801131ec1012614951a08093264106024c91062,0x62198d720f4e4f90cc28cf203c24fbd28fe10c14be7a31fcd0e88a3]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 226 771 [0x8813b043b0c406178313437b40c2b0606259a06239a2100613843b00c470062180308c02a9c9360187e68902016830306c751060b803424551119041510d42b4,0x5b442af252040889325a1bc6a25a886a25a88ea21a8207da062982a06279027755121606299a2058606278116591d82d0de80c3f081876137108030dc1818966,0x1d4d68f72a9ee153ddea203a54d71e5535866b12]) (by decide+kernel)
def stopd7_25:=stops 40 [0xc7ec616e3f670bb5c40e1b63f608bb5c4011b6b820c0491ae605dd6444f34ac5704acb0f63412b1ec12b583d820cac7b04ac70fa080ab1f412398af219822ccf,0xf8405d0eb4db1fc8ace176088acbb8c4565e84d428f7741351ee135023cc212e883dc26ae87b8e69027d706206b8fdac2dd710586bae0948f6343f65b8fdd82d,0x108446d900420db680841d610602109188605d90e84]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 196 789 [0xa57f9cafc9864364b41b6821b8f681180a2883682a211d44011ad44350230a9ada142a046150630c45686c422168860a5a21a811862694c30a1512afc2a7b854,0x5a92c6a24608d9d428518225951b04e0318d446e3c231a85685008c2a14457e08177a40811106c4ef1a82a1bb6e4441184b056c]) (by decide+kernel)
def stopd7_26:=stops 40 [0x30326c818197718422375a082293ada0af883acfd5a083b4252107b780820f7801041ee1060cb70830620f7107111b64041c36da0838758ec882ec20210292b,0x7d050c6446c850c62e480508459b6404a4284db0c40284d32014228db7440284db0c40284f320142b0d320142b0f30814348f23440284f38010284f3303444d9,0x18805f9e668805f9e61050c51d6286889b202864d901432ecd041433cca5420a19e61221425d840a184]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 227 793 [0x247c432be8970436b2829b449b594192e20488ca43187698d4482a20a884ebf5112e06c0320c1f031fc4ba41f0dbd4b4a42a86a268d420420c7b0b58ef4058f0,0xc01926688af24323cd2bf2bc96a8ef3523e57e4c72d23e212afe9a0c0e2d298a0c8b12948647da57d031f106458afa2419411f0c8712748653048afd30321c08,0x32ac53f220406479204192668917e18194e0a819464064f81064d8325]) (by decide+kernel)
def stopd7_27:=stops 40 [0x23cc20c247184242567d842419a7d84242f27984885f97612105f9f417e3b65dc60bf446cc60bf2e4805f8459b6404a42fcdb0c402fcd32017e28db74402fcdb,0x1d81761180a3ad82226d8222ec83026c8302eda302acd0460798418c0e308c0674fb08c0454fb08c05e4f3084851d6491136491176409136409176d091566821,0x3014558c60519e5b02ed80ce9769bac0bb6022a5db03c92ecf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 520 804 [0x432ec2832dd5c48659adebd96647486a0c42c920add6694d18394d1147c8194e1a88a3e4ea0954100caf019461a9554a10620caf1554a0c9f200cab052a91fb4,0x39819b6688528f5fc866b8334c5b96b48199e47368977c4196fcc519fa2421a83157f2998066580cc723be8b74198634744fc32fc28ea27ecc16092bf0b70ecc,0xa0673d37a1a833fc19f613ae96f66ca0cf731528b5a50066f90199eb70cc72cbd0c4208679833bc7368cc33ac08339c19c6cdd401966afe4337c19ba20432cc2,0xfc069d879f434dc069990dba9fa00d2f06958349c1a460d1f37ea0d131b0d0357e3152068d8345d4d9c344ce3b2f1c0e6d6911bae240d0f0685ad69af64341c1,0xd81a16681a860358c182abd9a2e4357c1a4e0d5b02068bad690355c1aa60d4f06a5834dc1a46e7d0d4720d171b68ab5a40d43069982fdaf51b41a0e1067d8034,0x486c0d8306bf9a0825f923517f03601ace10d5706a9834eccfa068d8343c067f835ec1aee0d4334afc35cc90697810d6f06b59a7501a16a2e4359c0695869d48,0x5ec7d0446072ce21b565fcae2455ec821b4e0da3213446ebf90d9f06cd8365cdf94ee4e8ce5ad21b21596880d936072bf8957b21b1e0d8b22bd9048361c224cb,0x41b3e0d9b20d8f06c1922fc30373c1b96121590dc701b8643c7d193ee2e81b760daf06d18365c8362c1afe1afcbf0dbf06dda7b92bd9036dc209b0c4fc36cc1b,0x1a36987a836fc1b66]) (by decide+kernel)
def stopd7_28:=stops 40 [0x12244cd1004799a084012266821004999a08d01246682021374c8d040410e99040410e79841809120610602449184203012061080c0491c00808e30808a64e3,0x4292b200911b61010459d61080208b4ac20620093336b0455b40488cb20d0119641a023ac2021213afc0404719af01012466820214919a0c08f33408614f3341,0x310046990043426d8ab90046d900428cb200851d64010459d6188023cc55c11761080208b42c206200913084010a42c2100]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 445 884 [0x460d1b46fd6845c86c6d0a21db418cadba51923b0280a46b18c6506bd28a968ec26313a289d8f5142bf508a09f0f562effe901257495f245ed1b21840c948164,0xb32f1bfe9ac6773a09c5942a2102c30a6b4ad4105acde5682d1445cd882c4e81344e3a4b34e5a22bf68e7a550a750ad101bc5053e893f4e3a493291940a45c81,0xe89a0b1a9b19c70fa90b04e09c69c540ed7e58614656952c80c6186f4940a151f75a205b456091a16378cafba26d341f3d144b4b30b7dafda1461911cc6082f9,0x59bc3358ce31c1e968cb45318855f208b05e32814e3928d40e95f4882c1718e0f4b2e5a0b05e36956ca1961843a714c2ea42c30bf4e3928c31e30a851a882a42,0x9c5a1a9ac480dfa3b6249d42815a1bc6a6b0231608b5a0441419fa9a0967c8208f045a2f8b59bc108318b59bc160568a594168123f]) (by decide+kernel)
def stopd7_29:=stops 40 [0x861451d65ce3d82442426582297446c828c88d9051911b60852232c1462e41462ec202442428584048b722610146448c8404291216101463e5ea47b200822ccb,0x649b203b25db41d92afd2226c87a26c87a2eda7a2ac24411561024411d61220851d61024410a4ad4dc10a3ac202ec292b080a10a4a820284292b080861c52540,0x55ce1762ae40e1f640e2236da1c4465906870cb20d0e1d66881c3cc7651136407]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 313 821 [0xda778d40d6f0071f8039fc7503a0c1052d05c0382cd035ac23601cb6681ace00e7f3440b0396c21700e07340d6301b1a81cee16088408414054d049b6443582c,0x8280d770657e4b041503a3c205806e7805de1d1614feb8f688661ae6421657e0906e5999515f8baa88401d0e12160743957d051a94ca206d3bcea14100eb9440,0xc4d10200e1886a21a8a2746a074d134418baf5a20438dc1d3616080c7874b814022d016859681cfe142c410e3307498035ec50b24b01657e283585428afc1047,0x134b46520431e086a074f9aa20]) (by decide+kernel)
def stopd7_30:=stops 40 [0x6801067cf60833e5bc00833e7bb429929c211096e52e7111b318e2236631c446dc6385cc6385d848c7112321231c3e43103869901a1386d8ab90386d862070f3,0x60f5216111ae1111109ae10646448a841918f50828a40d7203111ae1051481ee10514b78010514f7801111af0021035e004207bc008d0e780107e4f78010d2cf,0x1a2088d7344052ce73441a1ce6823415f48fc041373dbc040873d821d113c12358448a848d]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 263 935 [0x31eaa68768760cba2cd5302b2419f40ad92a8906c122ef0e35044028133c9177872a82e33ad8244a6011b42886705afc88530a82d06216bf291afca4d046a47a,0xd157430a02ca31846a7a551d831846aba750a2d0aba1f02340b12be95476022d2ce87ca0b3ad10276242de8547602e97743e08b0240ab905fd0f8c3a813b0a82,0x4d1081204a69023e25a22bf6987a9514746a29eb46a036535a94eaa2aeb42ce416369ae2beb44e182e]) (by decide+kernel)
def stopd7_31:=stops 40 [0x913dcd04847b1a0908f7f018b7f01111ae68246448a9a0918f55391dcd29c96e6855cb7f01081ae6821008b45cd04202528bf80840f7341080a45cd3a084117,0x6b8abac2dc822586b9068b0c720d161ce536889729b445b84a488d6094911ec10852358210a47b046948e6094b71ec12912a9e41137cb7086da5b9a0912dcd04,0xe883433c310687b9012127c212997a405c49e091912c454246587a8ab9058]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 271 902 [0x2e08329857e08547b853afe3da8294da0b15319aa6d0a20286234a43609a1a7220d823a82f46c3e82a0904a082ca7e4282cb685e9e942e9143f4ec852582c5c,0x9041d860d620cd620a81d9e6884047c640ebf02bc40d401d962464309190c0ebf00763803afc1503b0cd03afc4b8075f84825c2a21d8075d82a21dd5e08afc0a,0x1503b7c01dc603b7c083b6c204428d7c0edb142a076b82a076b8483114cd824076983b3cd043b2ca3a9041d8e03b3c08f7044a3a]) (by decide+kernel)
def stopd7_32:=stops 40 [0x8d094ced6845288cb20d08a4cb20d08a4eb682be88cb20d057ccb20d057ceb082be24275848b42bc2348477341db2bc83408b33c83412933c310686b906828cf,0x88d708402f4f7081822cf708184a4f70c4111ef1852d119b1852cad0c4052cc70c4052ce736b15f2ad395a15ed2322335a462b431068638620d0e720d0484cf0,0x2e9204f9045b8d721189d211911bae821008b43c2101291487908c5e840c40522ee8206208b8620]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 309 952 [0x67510620a851942a5a320318620f250c2854d5d688c1242a095f982485416188408afc41505c10465e72188163506342689c0a31627e88b824422976486205b4,0xf56bca23d25bd0f8977547c42c23d0ba2be907d34f746c98b5c2993d7682d02191e83108ad042a0804634651a0411b460838d0538da046205b42a35da2365903,0x44057a34621eb2e82052139b143e563028d425d0421557c58baafc78611e887486b056476dca5fd26a4a393a32591fb19442b499af80a5fd113910a646089381,0x2c6751093]) (by decide+kernel)
def stopd7_33:=stops 40 [0xe28bf1572028df15708b2fc55c316e108094845a1e404a476cdf084069c4a5178c889d08402f4d708188045a2e1031012945c80ed93e2a2e821045dd0420290f,0x483d593e4069c974e7204f862017a6b86201166b904e127c86225cf3c813e2ae79e40df157201166f8ab86206b90ec4f8b79027c807a93e1880a35c304596e2a,0x9182b5122a1230b5a245424645b915091444f848488de09182b4f509185acf58c34288fd09182b5126a1236e3d]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 324 964 [0x58647826b4191e208835a08d57e3c0230f27348f03c9c8af8202c499c2dc95bd040f8ae3b7252ee935251cfc62c8fc8c4631d2e6be9c6a5310902e8af8baaf8b,0xb32d035f3dc11bc7a9e864b055d4d03cac1504758647a03cac086d062372c6a5ba6152d85315f4d60a512b74cb40d7cf7046e2ce892bcb04bdd9808eb0c8f047,0x181e6602fb86c464488f608a836024e522025d3662c81e5ef710a8c5941e5ef731a5054487c890215c46e5b41682d9bf4a051f34b9692c13f45a51d358293cad,0xd8079f802328cc8941b0f3b29d2410c6186da244646a1079b94f46a2688a6]) (by decide+kernel)
def stopd7_34:=stops 40 [0x44ec60ad446e878c6446ec66c88dd8ca911bb184f511b9d9113f09113d09113f182b4bd8ca8bd8cd911fb184f4bc084a688dd29d0888d78c34288dd8c45688dd,0x80912dcf34244bf081222527784d01227b9e68a2fdebc7f084a228f709a211ec103a611fc134423ddd04895ee820489def5a3f841df2f894d113a4a6889f0d14,0x253b2ec39c40a3f439c41c3e41073883e439d517a1ce6071fa12225257e]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 280 769 [0x67d872833e2d0403d2c82587a38038841e864a886784c1de24cfb0e57b73d107978430506094cd876b9a07418303add5d4828141e7e0361da6288ef101b419f1,0x74594b00f4b07998405cd935f883d1ddf81e868f0426c9afc5a2bf694c8f0ca74c4d0da17670e06d67da20a886a24d2ba90448e7b3879f8d99f73d11226277a,0x5f0d63511ac346caa151228e9a4788afc0f4f0b954c82c4d040e9b0a19e6e3c5364d7e0a361d2e8f063c5d154c879b8310749a6c9afc5896b0c8f16880d82cf8,0x102221f95]) (by decide+kernel)
def stopd7_35:=stops 40 [0x4b85a862dc66c115624e48ab1270420eb4e91fc66c013e24e0801d63360921d63360121bc24e080244a849c10469d61849cb718f0090f60e7ec28fd041ce28eb,0xf60b55000fe0b50c00d70b50c01222c0823451d648234bb3011a5e8fe8208d3ac30208d3cc30fe96e55e28bf0455e5da9e8bea7a3f8fe824875860490f30b50c,0x14e0121ec0834521f21a20121f81d61a25e85abd9956f623da9f8fc014fcbe0b50c00]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 247 980 [0xefa1d85438d34908c0a5b944d13408c360568118994a0c66540994808205c0632380461513090c08c1982632150548e098c854485c08d0622954d65510c7896b,0x9824d120c4841510620a826f45f5ac2a5b9cc29e77c8ed40a7a2414084046244b111011885823682a145ac323f5a6a86d02ba86f040816305b4435134ee24044,0x2a88d76882a20a8843b8623]) (by decide+kernel)
def stopd7_36:=stops 40 [0xd48b709d0090de163485e875821475875981c6e875982f4307580488b12dc5da801b8fe0d1385c820d12e4344017a08344bb0eb01b8de29d0490eb0a70490f3,0x27409400489d2800c9226c19400489b52004aa7d06a45b06a400f65148be514801fc1a9243d807a487d002490fa01c121dd51217c0a8243acc00487e180090fe,0x7b5487b062001222c1801c48990604012264b8300489b620090f60045a5f2800712]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 190 987 [0xbb2cb82c105082a4708c408de148ef510626a8ccea2da8837144f3e221b890ed81911df40a2a28e0816350521435102d11cc302351c311441890d4415115fa54,0x15416d05d8240cd0204ec1330c37b442c258b3131c96082a0c60118266201647e213d2010450]) (by decide+kernel)
def stopd7_37:=stops 40 [0x5f024c90525460e243e4118487c984c90fc30f6e5e9822d2f5504c0e3f46a4c243d429cc243d4c0d797a080241495003f72f8100a0912a1a70090f62690090fe,0x5608dbc51d64920a3ac2049243cc17448758222d2ec3544243f2b1c487d02ac90faac7fa90f617bac90f63fbac5f1fc882f4113297660a90be0a31090fc30748,0x3442487b074c2487f2a18a2fc77d217c0bb24149582849052540861d20a4a811b88a3ac11b79]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 180 771 [0x50de0809b04d102691c2a2686f4d0385442d109a476a890b688ea24026b8628e80d034c562c81bc441035342828e188da108a10a8cc325820c4d10548e151054,0x2589a2161ac323d06c1768efd618ce6a20be3341ac2a216d466d52dc0f63024b]) (by decide+kernel)
def stopd7_38:=stops 40 [0x37d517a1837cb729f885b9018f19761be2078cf92031cf2ec37c73c41f26042c2b4f52b10c5b9a1553ff3d4d0aa803d430aa96a1855401ea6855441eba8554b5,0x949f17d0c00d72a51fc5f4316ef7e3e8840127c020093e1a20f19e61a20e79e6f7a3dbdd8f6f723f94f8ee53e1be5b901aa39764067a25d86f881476885452f4,0x610f2dd408797e2c6f825e8b1a62f458c017a2c629e5e8beaa495600a]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 255 990 [0x818fc2a6fe050a86f68b5a4cc3198628ed04efeb0444db2351046151031f9d44aa690a880a57c312c9652a23d826890812042120a82d021ac49a210840832de8,0x1893bc369a28ed120a62d6150ab587b044ef01123628e1519821982372a8208ec413bed039ec6a27a895d9591ca3be950415b0ca10730a8833229418211eb3a8,0x6e330a69d899e2047ef1d2f6]) (by decide+kernel)
def stopd7_39:=stops 40 [0x1ea30710af1838820ef2daa2084d4d1a696e69a20bd30f865ec00110cf11f8857868828e70c17b10e70ca965b861910e70d1281cea220a3bd444a077865110f7,0x71fa58dd4bd2c6ea20fd54d0c5b960c3403374b06188374c06193a13a58dccdd09dac4f04e96106e84e80646b84e8625c27430035c274316e13a1801ee5870c4,0x18c003d4318007e980070fb30c8b70c60b7300130e4703181c7a863038f75060]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 206 993 [0x21163481b08c4d9542828f8d44ea4431995a4b42fa2ce90442926e096ccaf71656886a22d49115443504b064110ac9b81f2d695ee5f6899eb691f5b49be44db4,0x23689dc899ad682fb91d3a913bc137796820b56b121704cc170a821b8620dd9018e810a882a268cd1544751009544211a8831204186ca6986ca68841882a]) (by decide+kernel)
def stopd7_40:=stops 40 [0x81c7da86438f70ca071ee1ca18b70e5505f85380586b8611b1c7a9800b0dd0853000dd3000e1f208c003e4c000ad3f4c00547e18645a9800c8f50c60b50c60bd,0x1fc1846c00e4d0318003934004871f40131c1c8d020098723402a0e37831c1c79860438f30c10e38f60cb071ae1821471af283001c8b0600b0722ea0e0e3ec12,0xc00e0e4c83020039320c0160e45940058391e5000e0e4e8009c8e3faa0fc1829c01ec14ea00]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 294 996 [0xa685188ef13325d90458e817028d6b13e9cfebc4048e29a3bfdc0dcbcdc8234da28e0902b5881f498e05186c48814514d60b826daa28b2c4480c7101404149a2,0x5428c1189c86f176899c0589641221c66e395441881230c422a86f01a609636adf6448da5ee87dc570d99682ecc6a22a8fb4823dd67d2358d0a420843dda0b46,0x4b0c420c9662927bcb1062733ee21885a2732151086f4c12d620dc10a0cd212fbcc724190c1063d628e0b4a618cca6143199]) (by decide+kernel)
def stopd7_41:=stops 40 [0x3cc32a796e186f4b70ca06f4f70ca0794f50bd505f8650b0d70ca161ee186283dc3280071330ca006e4d8328a07b865001622e194323dcab400e378b00583916,0x9323d8d28647bb21392dd4321393dc535916ea00323899a8a0c8f737750019266a2900649b00642727b8fea82fc328147b8620a0d70c17aa0f70ca0e1e618128,0x1a7505ba80f52fd432147ba86470f304a191e6a06f591eea0d5591e66eea191e6a049591eaa2]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 224 988 [0xb4842c0a4d61f66360a39b4ae220db3040faf05504d12cc5814828d88f73fd1b11b4d116cd67b8468d87d5bdc466823d6908647fb96d022f363ee50a89a6b420,0x6a6b0caf92e01f760407e5c5ac3dce3e4408ded17b81f3d8241ff68d60819a5ac48323c3edc33196e511c08c3e7ba0db4d63523d23621f5e03e8daf741884961,0x105235a0d63523d478a5c]) (by decide+kernel)
def stopd7_42:=stops 40 [0xa82fd400f47d8c04a00256a00123ec1001393ec53402c35d4004053f94001733fa52800713a5150be04a281d6a06f681df404e4bf14da05f88389c97ea0fa4b7,0x8bb5037a28ef50aa25f89c8a2fdd09c97e084e4bb1bd1392fdf15417e29a28bf14d585b8a6822ed408387c825020f9102725ec05000df0069e5fa80025a7f08f,0x1e1417f01417e69e3fa834f2fd47a2ec12814758c04a0eb504]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 217 1007 [0xf2c36237cb1202349242636602318cc102470a93486ca330a831ac6470a3432c2a20cf704011940fc42b83ac27ee0c6185111c1d6191ebd9496026b4192c41ac,0x1b02303e01f25c665bb4a96520a30c18d34663ac323ca150d852dc4838f98e8daf601192c0ad10811b0480d8608eb0c96835821021535b44fc113c4dcd]) (by decide+kernel)
def stopd7_43:=stops 40 [0x75861b92df1003879e20400f3c4008b4f6c540b7c40161af89916e0152c37802a387d0200a8fa2c0151f81de00be0ef00a8fe2c0151faa9916e19516e19ea0bf,0xd0541b1d6c9b1c3cc1326c799aab26c799bbb26c79892b26c7ad264d8f6353645b9664d8f50cd8e1e6181363cc5343363d4327596e19b2c35cb066c7a821b900,0xc24a00f53bf1dc31df96e1954cb70c35e5b9600d9622a566d8b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 403 498 [0x886a24764809ec245c07f180f99f0412583bc106675e854d612e38607f1825883f7defec05a2971fa0cffba0f9f024c8ff5b441884471a8212f610110a31cdb4,0xc0fef08eda20c0f820c968768101f70411bc0feb020d601fd625883665986353466810c966f03f9c222a439c4aa75c796048ba3a03f9c24af2c10d9966d104b6,0x8225532c06381ff60f87ff9a0b3403ad3441fee0f892e9a20ff307caa07fd9a07fb83fcc20a83ee902168cd4b04087f599a16026e3b49687607f7807dda25df0,0xd40a3f4082d6805822102681306121089ee8760b4210235a03782112e1503f8c7b886a0fba040820587f3a5eb8ed133114b80a19c46b6]) (by decide+kernel)
def stopd7_44:=stops 40 [0x6f25f060032a7b061f7007b06001fa6b862b32dc01a397c1800b99ec1aa17c4006e37830059b9160c10a03722c181503acb06a07bb21e52dc309296a18494b7,0x89a4b70c1ea5b8613d006b060ab007a8613d007b0626d2dc30055535e006006b860025a7b0608f007b05e8200758618080246180123ed70600b117003cab0d70,0x6e05b86040132261885035c305ed039c302a07186a198e714d0d40f70c6025b86040282461]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 431 609 [0x8204ec96d1344268841eed1083b1a89a20a88123a88302b0c2420401c1505820a8614eb2385578400c151d9ad064b0c48402c5067b82900890eca92a2d68120,0x4d10845b0c4bbe2d1d854968420160476cc9618813b692d00b00b67344d0be33406c100b04b114f1d85f6606c10bc72cc2385598400c21a833dc112cf70412c4,0x4407f5b3128f67cfac4325cb691f86a4d82ba8ea44fb864b40eb0becc5880587912d6ce1a9360a396c5c42116884239ee240b415860d028fd020b5a692c0ac32,0x4ef849b209a2101708175f258220263586e1506282e3d035f3dc11b87cd62682cc162202615790c29258833855784403cabc8614eb405f1058aaf211fad9885,0x406cd]) (by decide+kernel)
def stopd7_45:=stops 40 [0x283543da5060401130d50970c02a1ae1aa16e18800dc8b060073726418100dc9905a8601b9160c7a60372681834406e4d0352dc7b060d1007a860498f30dc0a7,0xc0800a48c3100401130c17a080246180123cd70600713322f0c00d70caae5b86006f27b060068e7b4a0c0095d32941889402652830038994a0c0802641aa16d,0x21e52ecb06147b860fd25c307e96e1f618b72c1811e6583083d431ab96e1801b69ec1880038898601e8f3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 376 1031 [0x998903509b83310378d45a65a79140881ba96282a3b3752c13476ccb3a6582682e3b4475108471c3108c71c1042080a718ed13310237a28c172c13be5afb4450,0x275ad8ce4a4493acc109a6b3a8cc96d04168ee3a968451db8238edc10466ed06325820414ce15a145ac5c9e06f4ce2e83e1b9ee8313b4376825008cde1534166,0x1dfb8d4119ad0a5a1477c6a5ab32c2a268ee3b44085a47a0a8810b4668325a075a05c7959cb6884c8c42c0759bfa30c4de659fdc82c2fb30368453d72525ba59,0x12c2a241adc9b1211ac325b44350503b041186b688165686da27e1525a]) (by decide+kernel)
def stopd7_46:=stops 40 [0xcb60c1565a860ab2dc309e96c19554b71ad0c5bc00c5b864ed2dc2e4316e184b4b70c0851d6182f411d61814e3cc30c047186245d8610b0d75c1961ae3cab0b7,0xf925b861992dc3021e53cc33e396e29a1851ee2ca18974f10c5b8a68604798a686107a984862de50604798605b8f329d0c5b860d12d43020873cc306796e1879,0xcf965bae0c70f35c1811e61b30a39c30f096e45e18b70c]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 338 1043 [0x82c2994612c10d43620c4082c4182c10549d6758cd63938c2a3b682c417c42282c2a214eeef590d8888105a0a063bd640a73688e564ad13f1024083108121a88,0xd064b1d850fa68277c1028a77d2a094f08c1608d464634051054192c1127e24150231a9a20105b446c5201121db67296a6b1a8305a01684d1066b13418c8fc16,0xb455106cd6223944407f5b36890836cc2a7b86296225df120c6e2446ed412c52a1b047512068eb0c972c0234d06311ce52e690acf586c4f]) (by decide+kernel)
def stopd7_47:=stops 40 [0x8a8ca70c5465ba038625c305e8a39d564316eab2182f4f70c6da5b86f459860428e30c08614f30c17a08e30c48b30c20e1e6181083cc3742dc327796e39a18b7,0xc6602c8b7040283248c9a5916e2820191c601f3591e629a24ac8f5a40095592646849401ea0a80469d63fa0801d655f40bf2af645b862dd2dc3762dc5bc316e1,0x40190a48c0322479d4645b54644b80a8c8d7a8c8b7e0c8a7054191]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 405 792 [0x8341922108708870390cd30d3528420ccedc41ec89e08d455114d48474fd77caa47a120d820fe8f42c42206f041fc4b11024b30106f025df168ec0a0b8d94b3,0xe909054972502c439ac42122ed24b1017c9d1108742122ed3ad2109308458c21211fad9d7da20108f02d1df108b1b041cf696020b642e0c94750da044afc6681,0xf6b2d66b4191e1535a682c0424ca3f140bfde3c3e1c3b2ca65b48fda326d5d478127dc1a6cd5c8f68c9b1084b9054108f0277c05a03e6b1341661ac123602e06,0x10a714f4b410a308408109f084d8401ffe661f760fb7738913c95dcbb133057a69414a16b1165cfb89a20c0f77472c255e20c4815ad01bd22fad6189a1bda200,0xdfad05f3a8215e04bbe0cc47b84b84bb4420c4531a8215e0c37eb042085f9602156]) (by decide+kernel)
def stopd7_48:=stops 40 [0xd60381509d60381c3ac100e075d0245582a020eb2c0a81d6028123ae50201410ba9409f049a81d608026a0858014f2f841ea13e01f3c9f1a700ab67b00f4c8f3,0xa13f51f449f0150e1b60805436cad40177281001485801bf2ee500247d54144fbaa84fd4385d82a85d8027126c26c0136009c4bb040130a42c26c01760381bd9,0x15095cfa2250150fa2b5004d801bf26ea1c26c15426df4e]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 260 1068 [0x9acaa21134e6036e2d0a472ae6550de750414bb4eb48c59d5fd07fd68998508cde1857a851201619cf420a0843305c7cbf71031c3108319ad442660af0467528,0x4d02318cde75101be96ed0a150630b708eaa070a350a35040e8168d6f4afc9e883a4189a73d0808c108660b8f28648e891829ead6d1082a2ae9acea2105442be,0x14fd8fc10a8a3a57d08d44346a7a832dd2051be2a268d40f182ae854378d4]) (by decide+kernel)
def stopd7_49:=stops 40 [0xfe1f60801d658008588a9a2b32dcacc417b50e1740aa1745aa17d50d1cbe409a85f547d52f8d66a17d5095cba225a85d00a870fa0402a1f481200be4090150fe,0x48eb1230048db1610048db0810048fb0dd0048fb05d001d61e600e1f4083cc01f40102cbe5c0091f6015849f5611fc02af93eaba009f343ee00f6259004fa798,0x80080197001003ac47c115623e0801d60090a3acd00247d8c00]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 339 1039 [0x668810df008258d608976863a7b8847b822a9eed41b886d841ad6a2f71210d4406e825e2157d66e086d80fc42b83ac33dc5022102a08f3dd0c40b8156b3a8842,0x5731c10e75b826611c431c850a7fd249ac430dce9fafea38f57389c9ce08de083f8afabca4aa1b821a88de1510d4107b0cd6a2686f420408718418cc437c021c,0xb81409da992810eb5fb2d104b11e9487682f8333dd04435d6e2a8ceb0bf0421c20a6037d6618cc154904210f3087780413cd043ac26620c40b44fedc3f4fcea7,0x341065a2e3935c46e454a940879ae394746eda333bd04188e4a97221de480416c20966ba0ec2fa04065887]) (by decide+kernel)
def stopd7_50:=stops 40 [0xdf95637efb25dca2428eb0446228eb2b5105dca04205216206fcbbacfae5f15a8e26c6fc71369ea23e5f80f481a798ee80f479823570075867820075f80400eb,0x5632f4c522f0c522f4c121c7d878ac1c6b85d981c6e9630b0722a56e60bd3150bec46071ee62117e35215a5b98a45f422a52fa568847b4a0e9847f0df8a2ac60,0x6a4c2a3f55947d30aca5e980872f429cc0569ea14e6151faac63e98]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 176 907 [0x620c10ff4b40b8087f896239cd4421ae2ca9b78a86faa823517b887b99b4435043ed1d054a6d10ec0e86a082396b68208de082f8106b0581292188170a33406c,0x67c463a1414c310b3e2ccc889d44218842226443b451c8990105a28e203b4523589ea233ed14d4f7123ad36413d8]) (by decide+kernel)
def stopd7_51:=stops 40 [0x74d64c0e3f4c542f4c3658391d6c15a38fd0f16c38fdc46071eb88c0e3f43c550e3f43bcc0e3f4394c26374c2610f374c3ed97a62117a352602b4f51a930d8fd,0x60bd2c6161ea68b183d4b18387c960460f9302265e982438f90f10bb30391d0f130b0722a1e256e60fd3150bc315131f86131c1c8c823098723262a13a62a0e3,0xc11997e082b4bb0f1585b878822ecc06a9784e6609d303325e981952f42ecc13a176]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 264 1088 [0x14a82070c370108c28c5082b18a128860c606f1330a031f5ca6e4c0e318e67c4f7699f23973ad134d7694c30a531a884d0a471cf8886794c23000fb11ca84511,0x7a8840854423a8830442e150d8d4409a6a12d1ab1763b4154d23cf95a23dc167d1ef9f68905316b10a81c3063694c2b418c42710608cf11472618cc42cf3710c,0x67c13d8d4420a884d10210a88f6d29a3d9d448976881]) (by decide+kernel)
def stopd7_52:=stops 40 [0xc363e5b05697a2d260b5c460b5c460bd30a8e1f208c2a3e5505697a1e2a8bd30a931f861517b9fa1de60bd0ef30a8fd3c51fcc7a2ec11814758c0460eb3048bb,0x9306165e981ff2743c4c2c3d4d078983d43c4c1c3e43c41183e4c17597a6103cbd309851bae8c26374c26387c823098f931c0ad0e1305e986cb0fd30d8e1f208,0x411304e9837d2f4c11997a60fb4bd30702b4f904602b4f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 402 1099 [0x814cc660118227780891b14777867cf62099f0bee28f6ef06787b9b8e7d0a0982f39e967c661bcbd44c448e194c109ea046d1dfad98155bcbc135a0f9a42394,0x447b8bca316688e28047c9a0a023113357cc8cc8ed0508af99104633628e1b05a7b414cf60a0a304b5651ad3a13466d64bbb23ecd704104a7b96948cc36841de,0x40a13440bc1d6b3e7b8826d3dc424a88110b860b412394db461bcf6900b440a686c45368a08d0845912189a6b862109782e9dff44b44070a1850514c117580ad,0xa662f62267d08148e21c429a3da11425510228bbcd70da68a38d46609ec10]) (by decide+kernel)
def stopd7_53:=stops 40 [0xa71808e30a7245dbf08ee14f48b60a7a45b88d921c7c88dd42f0c3ef97aace3e985672f4c09e97861f74bd3078a5e9812d2f4c7a2e411814748c0460e93048b9,0x136136389ba87071b60aa0e36c12614390b4c4871f413638bb0e5a84fd410f27ca94713e2c69871bba210e3d83a610e3fa1261c6f681c5b8748e2fc29c4b4b70,0x9d6a15c1c350be1e9a85d103d42e8d66a0e3f89c47]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 226 1111 [0x101c6a085447ff51c1086530a882a20436826a98629f2a9b34d1470418a3d3100c70f1184623bf5b354a4634d133286c125134491ac63c7c7a8100db884153c7,0xaf7af430b74ea17e95408c11fb485c618abad10664695f6dca20a9d3a06f3236a811a5435d1a82e05692ce1e4660bad435d06af6750236827329544076880ed,0x2988d454c504cdd2109fbb40e81406f]) (by decide+kernel)
def stopd7_54:=stops 40 [0xe55a47d800871964850e3ac6121c75891921c6d8b0921c6d840921c7d86e921c7d9b38e27cb085839153456e5b95b882f426d30e3eaa26387d02a898fae150ae,0xf0f455f02455f01070eb05c041d7c096cafe04e25584df02ac38410a3ac38414e3ccb070883d47a496cbb20725b2ecf5530a3ac10f58a3ac7ac41c3e410f5883,0x2b6882f42af815b4b815dc0654ae2dc041dbc041bd9d7c0a8441d6542ad655]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 180 1119 [0x21188760809cb4a58ca7599501c60b1a6608627f6e219fd48add4bedc29ecffa96fc114d1fe7202be5fc453bb149d453533ed3b742a04618842038544530a084,0x94545f5108304e65be544603255134415f04e2a45b510623019123c40e8238a88e2a5a15a6b1088647b4371254378073da9d]) (by decide+kernel)
def stopd7_55:=stops 40 [0xc334bb09b7e72ed3e426cbb09b7e52edf8c26cbb09b4c28eb271105d824c20521613620bb05d131d6a931c3e812a4c7d27baa2f97024c290b5c1365d965498fc,0x9c2ec1183976595ccbd0422628eb04ae25dbf48fc29e98be044b698eb0cf0498ebf00931d7001263ad5bc11569890a3ac26c515613738bb341365d8c09b2ac26,0x6828c41ea14620e1f20828c41f3d028c41fa2d614620f5d414620f5573105e983]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 335 1122 [0x8960813f0a826f142d0065cb5114aceb35b469d11a258f1093440461ac044f9d04c785681182d6350a23f990a8ef1154378ef18c33e1502312dbe429acea7b94,0x456e242ffa44e33ab9058de398c359d1a1d7451d5cb414859acb4411ed0a20480a2093f4154bd4a4cca42b46fcdeb319168828eb1a88de295ed105125e2265f2,0x21388411831e0729de56880a24ef1482a2475108157c6a2046f4099d7c42049fb44186e0816230c968f58620580461515890453018c12b3209d814615119ac85,0x318908421de]) (by decide+kernel)
def stopd7_56:=stops 40 [0x7a585ad51ea5b52a3d7b05197bd828c51fafd63fba0a314778a8ba0a33dcd0518a3dcd3a0a33dc10518a3acd020a33cd3ec7b0a31028fd7414620fd0a310b0f5,0xd40842625950a3f5d16547e9654b0f5345951ea5951c3e4b02547c96545ea7e96546fe7eaa3512f4b2a1071392c095084e4d44417aa8d4441fa5ba2a3f42ad51,0xd165753d4d161071312de841f2581081494960fb04212934581084c4b08247c9605d042525b508389896]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 254 1136 [0xff616587b92ebd854cfa3609de19f141f08c423d831864b428e01da1469163c0630e30557d051e4120828a11e050c28c4fc96d0a80067c032e0a08eb8021e688,0x8df854a8c285428cd8549682a546568ef360472c104b9fbad167d0277867c57b8842258828ef5814cb51d16fcda4232f3ffba8f69a08cb10462ef379f11ed099,0xaa2049510ade152e3d61186258e5ad44d0d862c8c63420ef365028c6051a2]) (by decide+kernel)
def stopd7_57:=stops 40 [0xc1f6092334581069a625890a3ac904a97622248bb0fb24559a2c48f32c484acfb2c48334fb24fda5d9eb922ecb121333e4544b083d4d16101fa8a9a2c1762115,0xb2b90412a75ea0412a79822eb2ecb15c823ac117e976aee5811d61760851d64b208ab0fb0412a7592c9604759af058124668b0214919a0412a799a0bb04799a2,0x345a11ee5ca3b9a2e52dcb17296e682ece1e654e08ab2a70428eb2ed0428eb2c0bb0a4a4b0284292b0412a28e]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 280 1148 [0xa8506dd23989a27e510455127e99b428d458c4fc25edf828bac59b442df854b75cc1199ca0a24bc6dc9768209182015f146a24fda141163c8df8d4420a89054,0x650cd61658d437b44268a5824d11bce30449f820afd4427c45bc9bd48c6a242e27a88c3e46a213ed09f563d6ef0a2102696f3ea2b7491cc63368de30c2850473,0x2196d2de840808884e45214bde8443741f4245535a4d3de750a31082a47a04cce36880a7523d]) (by decide+kernel)
def stopd7_58:=stops 40 [0xb30d2dc5ecc36b1eeff260a5fbfb9be97efea3fbf98fefe23f9614f2f4b0a78a3f4bc6117e5b4423dcbc4517e5b40a3dd5e45f5791fdfbc7f3454e5b9a2dd8f5,0xb7a2ec15614758c0558ebac48bb125ac5e9fe93296e2f6b0b717b185b8bd822ec5eeb2c3dc5ec1563ec5ed5f4b70abac5ed64052f9756247dabd8fd595ecbe17,0xac35e5f5612d2f9ff47f7fb1feb7a2ea]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 175 1140 [0x70805f4c4475ceccd8830488c8101c2a470c42182d1348f4c5ce91ba624200e096a67c47b52c487d2c050cb0125825ac325824360c9620c4350485c550a2379f,0xd239548e194cc8e5070e9a268cc35ab482bf208489c33066082388a6750488c22a8848acd109139a20122]) (by decide+kernel)
def stopd7_59:=stops 40 [0x890669f6b890bc9f6b820491f6b84123e75081193d55081193f7d06a9740835451d67b23df60d52f571ec9761aa20e1f20835441f2a835441f882620bdad48be,0x682dd768847bc038ee1562325ad28052fa00c7f1808464e35c4851d648464bb5c3091d67b648bb5c7b648fb250025dbff922ec92bf976b892bf9f6b848c91f6b,0x20f36c7d1778fc086e441d78841c3cf1021079e2e85be216b2dd7]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 267 1162 [0xf8cbedc40857f00197157f028153f8e51140508a280cb9bf688b768914c105408c0a2dfa019706070d1ec4033eeb64aa20dc38d441bdde6cf629a24523b44070,0x9b44b8d9013d8d44080ed03b440714c647681c30230a96e9a24318cca308c4731054450c429f8cda3286202be56e8313f37b9b7673ffafe0121a396e00af844d,0x6886337cb481095a14d8290b428859e6e2d1204d0de5523d0901bc08e3d7bb226cde149609ed]) (by decide+kernel)
def stopd7_60:=stops 40 [0x1f40950d59f45dea8be2771101a7593bc05883ac9dc41c3ac113b883ac3ce117c083cc51d66ba3dc04882ec41ae9760ba0799d61e64665f02e8d8eb0f36c70fa,0xfe5f877ac196e82aa8bd581105f8c04a842561de3041ee0ba2a3ad511997c1dfd0bf5481e5f0778b596e616a8be1ad545e8880f2ecd0441760ba0d59d6a86ace,0x1a2a8bd0ef145fba0ef2fc3bd616e1de30b70ef045d87782547d87797a97e1de6]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 265 1175 [0x1bda0823394da006ad1ed0a337105438cde1edde2167807dbdad7ea2370c08cde088177852dc2a20b741811820b768537820411ed11bb502082719b133029b88,0x14436841258339dd046c6a046da14107b92ebd8d443bcd86f3e92f44d29a9077a46c40ce5a0cfc74206c419f682d134100fb15451c505b10283e14c105408c2a,0x667ba688457b18c12583503bc31141de2318330a086]) (by decide+kernel)
def stopd7_61:=stops 40 [0x9764ba0841d7a84123ef502e8759e18efa8f0cb784a8bea4a8be087545f05caa2f60447f5811ffd2a2ec12a14758c04a8eb5448bb163545eac2aa2f4bdc8b4b7,0x2ec940c97702e48bb2502a5df42455c0991996e6b63b9ad91996fd04123acd6c416e0ba04a9d65720841d7a8b94b7d40851d7a897411d7a814e3cf5122ec1185,0x684123ec608247584088247d86e88247cc0d92]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 429 1179 [0xc971c430a2048e092d0cf0fc710a8cd47e18823b4661529c91088520391d089fa0927dde051084cdde185040cc11ffd334cf37077891b00fb2f667c40a0f8152,0x78cb622423696f483134405398544fd2961ce204fa653f0408231de256f0da13328947423105456f68a586ca16f48121028b68f78914c81b41f960821b0419f0,0x101f9ca4b7e14015cbf9f6cc767134e608622dc1994f5e57311065b4afd11ecc6a10828fc4cb4f5e54f44d0a342b7962409a268841bc1204d0df2c134b786207,0xe8d450285023118d027ecc972a59d38c4df889b11410aaba2bffafe3894808f95ba13f2dce607e226e136e02be4fd2056edf9ffd7f3e898e93faa96e032e0cb7,0xa2f]) (by decide+kernel)
def stopd7_62:=stops 40 [0xdd242667ce8105bd2255107d20bd2107e528212fa07c7f81d1ffd206883cc777d083ccd7fd083e433c1083afc021075c00420eb18304558c1821075882428eb,0x2665d8998bc9761022665d90f922ee094917667e48bb197242667d06e9214758c0dd2475928232eccf4917648f74bb0dd12b2ec584374bb0dd1792ec204374bb,0x9fe48bb0811232ec204334bb081242f2799213314759a242667d8c24266758998959762c2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 502 1185 [0x9579340f6e81204d0de0225561de6c4a684cda0b032254e154eca0c4ef52cf78270b26eb2210ef52fdec14a04a8dc2c8d496253e1a84ef46c5a7af29bad0aadc,0x70197096385a5ba12c35e1209095f812bb05412b7009599a1b0a893f1b769834c7258902688102116ed106e090718848378a97f60828e20345504abc1821c2a0,0x2cf095b9a24fc19cffe77c17f6825beb739b4104b6c00ae05fc4acc2b712d70949b9c53fb715cda204b4c096782dc019704f05fd6b5fc4b2c02be4fc1108b41b,0x912fb0adcaa5b897b84978db92e1825e6049f8355bb7e60d2bf84bc12d723ed3edc6a096984b2c258e12bf0cd0225de12eb1ebc8973bbf12e321025be1297341,0x8b8259837e25fe17fb76620a38086ee29130f73c4fc400cbadc2a0966cdbdcf2204c2cdf85413073412fb0962728d884c0cb98655299c015c25ef172025fe32a,0xf84c8c4bc4c7c2636238032e17f82df86c2a0dbdf12cda60128f5e5274130b2b7044bdc7bf25b32267cf669fa131711d0db9226260130f09838102606104bcc0,0x265e04286a37e099594bda7f120993927edf8220d80a]) (by decide+kernel)
def stopd7_63:=stops 40 [0x18bc97619a2f25da7e922ec941897669248bb2505e5dc16921793ad4249177056485e4fa0812428eb250525d922df2ee09c9176a0248bb3410248f30811848e3,0x448334fb1848334eb1610cd2ec58490669b624648334db50d2419a75c19920cd3cc62c916631648bb18b2419a79949922ed42c90669f419a2565d92179147589,0x189245d8c49212b3e4a3490959f42c24851d64a0d4bb1611848eb50f245d8b08919762c2484acdb2419a28eb3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 597 1197 [0xfb40fce68402be109a3804e6206fd0f7c1109a1832dc133f026762fcef96e813f131f08137e266e133317ef1a1e93d344086a099381098d9a201307332a7eabf,0x61d28426a614bc4d1d6edf826764099798f79e18265613230209858ace3cfc89b18135f2bc1997e26b61357065bae681026a60ebd02cbc473109a784d2c77c4d,0x7acb7e11c5cc102a70851f4426e668adc3125fd1ce5ed39e26de279dd4c739886a2109b582dca196eb9888efa1a8adc4460d281367225e16ed17f46da2671534,0x389c3909c1844ce00ae2dd007f1c4dfc0bf9b688da24114c137b0afe28ed17f428e05b710bf109b38104e626ee676e054e19883608c1244fc045fe97f136b5b9,0x488271640afe832dce8a413bedfafe09cd852050272e491744840dbf7920df8bf8f7c4e4cd04ef24e60dfab7ef24138f331689f865b89c58ef24a7b7ebf89bda,0xb09c98e713870237e7932cc067ccc131f015384213af0897898d9bf13f10271e1013ab03313830274e6827460b7137f37ed04e7d6e0dfdbb4da263826fcb75d1,0xe27768e088e2e444efc27765fc51c2a09d3adcad04e62688109db840261e4fc724913b709f824020adc4804ecc02be10c019734e2a63b7e274e13235ba2fc139,0x4f1c84f0c20800ae2dc059f50848f46cafe020af]) (by decide+kernel)
def stopd7_64:=stops 40 [0xc024558919214758c1232475923df2ac48c91ef9d6a2a48bb25f245d92f891923ec90a12b3ac61212b3ac48c4acbb123242566da89922ed44490959f231248b9,0x4a0e28eb5052428eb253851d619e48ab0cf2538eb1b1245d8b8922ec941d97707248bbf048ab35e091d66890a3acd129c79869922ec21c9176a2e48bb2506e5d,0x3c020873ae0021f93ae00234b3ae00219f3ac59c90a3afb121475c22428eb1872428eb2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 509 549 [0x59e109eb84113cf09e184e25989ef82a09ed804e8d6edfb9d2273eb710b98e09cc4f5c951009ffd7f13bf4713d301ed2279e13442796109065b812db8626fd7f,0x9d227de05f257345b884fd09f58b5913e7008338a9f6e9f89a47113db09d98b5977a53417024d89f18b5956e2766013df0225a66715b9113d309e384ee59b442,0x4275e133717e262612e30213ef09238e789f584f7c26564be496ea9c89fb93304fcc2089f384264e10594fda5b89fb3b7ea3812cda2e627e62e89f181b75f253,0x5f88428261738089f8b81231c106618ef8266281e5f2638902140b39d224df80836e028ef8afeb50501c0254e6828060460c810f308779065f909ff84fec27ee,0x6828b7978f3da8cd3f04151054415100afe25531c4b2a5bb81222fd3440955a5fcfcd206a0ccb0d448bf133f0cd3f04427e214133412030806638503c33133b0,0x2eb3356e44b9c18219d64113e422fc142b0a1380508c26636f220a9cd084d6d6e22fc141f0a0d8e714170237d22bce6cedc2a09af844bac213570be4b3056e0a,0x1c2600e2f090620de30a038408df06277a9608377c09d80a1d86a06ed8375c280643b0105b08258a1b842426121989af82a0a198484c28483cd040228c285e1]) (by decide+kernel)
def stopd7_65:=stops 40 [0xe08254eb047de5d825872ec33c10c29d65cf38bb83d1ec33c10469d60834c51d608de4bbf00834ceb0426e28eb3611efc021373acd1b09760821c51d609064bb,0x894451d608e0451d60853c51d60a10e58a48f4021471e80428ebd00a10a48c10748a3ac1074c214958241b14759b18a2ac61cd8c51d60962451d60861e11d619,0x3e119f2fe01f097ead225a5ec1f8fbe9474ab1dd58bf4718eeac6966b17e8ab51bf45d8ee9af9660]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 334 1295 [0x8812066847519b4660cb12689344751021601186144090544d0f9948120cc8c77eb4266ef68848e09a2008c0a852c318a96811b428824fd020be3341ac408d68,0x50594105cdfa4b2c4de8723137d9b7a598b5c26bf05cb0506b0df649094cd6c60b2bf0960826fb251a05c7b3283ac5b1a68cd77e9c66b5120137168519941736,0x8e7c607da20c51c1008c10800ff5341850e829801fe475023a68286fe8028640ef5e27a356f096805996f113bd051019d824a4124fbbc0a210998206671a0be5,0x3dc]) (by decide+kernel)
def stopd7_66:=stops 40 [0xa45f068d22f44f5076134ea84b1fd064517f0923f0e0ac796e38308e5b8e0c2296e1a63825b89b8e096e10e3825b9a58f2dcd0d68699eb0863fc208fe1867cb7,0x8a3df40748a3de11c097d0853cbed1d8b718714f2fa15c77cbf1df14579338a2be1547fd07065bc299c197f0a23f05597e97a1563fe4ec2785595a1a348bc0d1,0x1d30872cf7d01d25be80e9847be82028d72f1d028f73e3145f8748e5]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 227 942 [0xd42c10091c484075a811f1121c23a4d0a2050a038934417e6b88fbd63525a41ac051b81f68a995437823dc6a2038d4482a24d1344530a9ee4baf6d23a123f3dc,0xe0a318562cbb732c4203608dc6a145f064b145b4b0515c3523c514c3523c323c33e192e384b691fd9e45751e969360999b102ecd0ad6b5c35a90ecdde1bc47d8,0x4746c135e95a921bf679360a3a8]) (by decide+kernel)
def stopd7_67:=stops 15 [0x7ca29e5f9f28a2fc59c53cbf543845fe8204be8205be80bd29f410846be80bd8473978e8847b8e590096fa0804b7343845bc23e32fc3a472cb7]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 100 1305 [0xf608d94125b412380b4023523da85a96d10b0481366f2d98624186da998cb6a198b41065cb05210809b8f2d4780b40463470d8811bc]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++stopd7_1)++(stopd7_2++stopd7_3))++((stopd7_4++stopd7_5)++(stopd7_6++stopd7_7)))++(((stopd7_8++stopd7_9)++(stopd7_10++stopd7_11))++((stopd7_12++stopd7_13)++(stopd7_14++(stopd7_15++stopd7_16)))))++((((stopd7_17++stopd7_18)++(stopd7_19++stopd7_20))++((stopd7_21++stopd7_22)++(stopd7_23++stopd7_24)))++(((stopd7_25++stopd7_26)++(stopd7_27++stopd7_28))++((stopd7_29++stopd7_30)++(stopd7_31++(stopd7_32++stopd7_33))))))++(((((stopd7_34++stopd7_35)++(stopd7_36++stopd7_37))++((stopd7_38++stopd7_39)++(stopd7_40++stopd7_41)))++(((stopd7_42++stopd7_43)++(stopd7_44++stopd7_45))++((stopd7_46++stopd7_47)++(stopd7_48++(stopd7_49++stopd7_50)))))++((((stopd7_51++stopd7_52)++(stopd7_53++stopd7_54))++((stopd7_55++stopd7_56)++(stopd7_57++stopd7_58)))++(((stopd7_59++stopd7_60)++(stopd7_61++stopd7_62))++((stopd7_63++stopd7_64)++(stopd7_65++(stopd7_66++stopd7_67)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 stopl7_3)) (LA (LA stopl7_4 stopl7_5) (LA stopl7_6 stopl7_7))) (LA (LA (LA stopl7_8 stopl7_9) (LA stopl7_10 stopl7_11)) (LA (LA stopl7_12 stopl7_13) (LA stopl7_14 (LA stopl7_15 stopl7_16))))) (LA (LA (LA (LA stopl7_17 stopl7_18) (LA stopl7_19 stopl7_20)) (LA (LA stopl7_21 stopl7_22) (LA stopl7_23 stopl7_24))) (LA (LA (LA stopl7_25 stopl7_26) (LA stopl7_27 stopl7_28)) (LA (LA stopl7_29 stopl7_30) (LA stopl7_31 (LA stopl7_32 stopl7_33)))))) (LA (LA (LA (LA (LA stopl7_34 stopl7_35) (LA stopl7_36 stopl7_37)) (LA (LA stopl7_38 stopl7_39) (LA stopl7_40 stopl7_41))) (LA (LA (LA stopl7_42 stopl7_43) (LA stopl7_44 stopl7_45)) (LA (LA stopl7_46 stopl7_47) (LA stopl7_48 (LA stopl7_49 stopl7_50))))) (LA (LA (LA (LA stopl7_51 stopl7_52) (LA stopl7_53 stopl7_54)) (LA (LA stopl7_55 stopl7_56) (LA stopl7_57 stopl7_58))) (LA (LA (LA stopl7_59 stopl7_60) (LA stopl7_61 stopl7_62)) (LA (LA stopl7_63 stopl7_64) (LA stopl7_65 (LA stopl7_66 stopl7_67)))))))
def stop_x_7:=toC256 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2695=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 466 466 2695 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2695) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x5297730f17678224bb4020f1f2e1017680a0a3edd20287d940a52ee6142eca04497680a083e5004997681f0a3f5d207c7ea07c70f90481f1f2f8224bd40d8bd,0x320007b802612fd0006c7ea00038fe411051df32217e822083f5008797e8041cbf4814a5fcc485fa01090fd400121fd302a4bf4015220fd407851f6e901e3ecf,0x4140bf400281fe81916e800323dc3202dc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 694 469 [0x5833f9c0e54b1a4b2458a44f244bcf5ffca9c99b25e50410a218891398604608168907b66550dda218ce6082860c61b3227c1146d1269ce150acca6ca86f87b1,0xbf5cc4e080a30383c6224b28b691a850c282efc2a20388e653d73d0644eb6465a2a68ffe04c41caabe0af4f0287fcebeee513a712498d1ab922ad2818cea20ab,0x910522d1ceb0c432d20205691fd3c0a1ff35ee5dca274eb4932235a245ba50319d44d0aadc19fce3852512f3da8963a53a48d2ab204d4b94542761655e094420,0x8d25ae44831345ae52a20a850dc3125ea41235e07c4762ed28374523823a886a08d34821b88047325230bf098ce8d084c8d4286140a20d24a011c9948a2416e,0x70d70535720837427b284fb4efc473028d41174917a91026e5b1a822b92305284f8848a6e6b829a99041b824d1c88f60bbf042d4c9df8215c758b748bdda0854,0x2a29e6b691e331af93bed122885a1c6d183ee8aba31281442ab9c613046715c1d691fbb79220a184c1981442b3c28845f72c729e510ce5298e8481f5a15db49f,0xbdf9ae5b05826fe5a14126e25a23d9df9ae3c77ff71a388d991e23dc04d796c47717c95795a08ec5ee41d6a23b8c3dc4169fee9cb60b28d849df]) (by decide+kernel)
def stopd8_1:=stops 40 [0x824038fb9838bf0891c5fa01038fd0e5405f872a01c7fa01c21e7f8e48e2fd0182f50181c7ea00028ff4000e1f6090003ec005297e31a00bf001125fa00020fd,0xd882f501c2883f50081473e5009a883e5074107ea016b107eea4020fd303e98105e93c882f502a2f502a107e205420fd401e620fc402871fee900e3fd01c1c7d,0x10080a53f504c106ea09820fd4031a20fd101125ea0101127e89]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 937 514 [0x42190d0cade8b5824041f8d6d02314a823b3bed13442020ec330c08571c61305dd081f1c61510b8cb44739ac08570130213dcf0212c2f020dccf4df0285371,0xee29a752501c373dccf88439821bc0213cd843589843397beb25e1fdd0423b3ecc8f11ee1aed0dca311869082f2ce8cca304218c3b4151042f8ef8042d80853,0xfb38ae0af37b46e249844d83f08970ae0afb3d086b04339b8908932f769ced1044789fcf088b1b008871ae4bc220c6bc68a4ffe7b1be3ce10fe087b083710ce1,0x40883043b8e34d39c4045d8986f1be0459842cf27f370a88022dc246ba04083bf08b309a0873bf089b010e618fdf844b821bc115e08ab045381108a3044f8981,0x70411a3908a30447821fc51a08c734135c404618480de210a0d29a49089f0445821ecb5d3c4de01fb38117e5710dc484c08b707e9e79570221c4cdc22ec7195,0xbd51d09811b6e7a17b3c9fd0cf9e85ecf4df0267b371debdda2688235c4f0234c6c5a7b108c708384678108cb04538efc5fa4224c20978710395ee08906e5182,0x629bfec0412067f38604838240c0808ff0c6b189fa6749313342f67c79fc23ec7b10424047b823cc2823bc7b4ef023ac6cdd04738411c60ce9f621bc08df2542,0x39e048fbdc362090f154090b07b408224da790091b7b168a5a046d3c8ced193d7b453ffcf6df0917048990487bd8b437820d853a29ba20220c090b14c11be13f,0x9372f7067f381c24cc824bcc3cac328ffe1ec7dc24ac26f5c249ded5990c1788d8a27d4bd4fb43704082047199fb04d79eda21879369619109230621067b05e2,0xcbba1ecea2412b61f735d004ab809530f38b5d218129e041296369db910251dec56bc19e4b8d74a107b0250cbdc19fce3a92127e4345213f7ac24ec30f2b0ca0,0xec7b8b0c8c3ca107b025dc04b99a20c096f34096b0a08bb042b901325d424e8124e1362047f8237c2eefb42104240a090f068259c12c6095f24127e093320220,0xec33c5ac4e709a713c4268c6c0963130267dcf413361784cb99fac263c7b1099373d02f679ac263c8257c4c262dcf0261c2f0260ccf480221cd0dc425fc4bc25,0x26bdcf40bd9e13560098f0867096714c75240e21be08825]) (by decide+kernel)
def stopd8_2:=stops 40 [0xee609a97626a1125d9c289a97680f9cbb402051fae90083f50089c7ea010b0fd348041fa10a8041fa804583f4620107ea01070f9048041f220294bd4020294dd,0xe2ca2f8b28feb223789dac2dcd09d96e27670bb13b045dcc3852fd00a38a3edd201473ec51c294bb9828e5d8a384497649a80bb4026a28fb74804d4fb1350a52,0x5251fc224294bf981125f89d8a2fdd09d97e3fe2f8ff8f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 764 611 [0xb009b76bd70268ca6323d4138646f109bf3cf229f0cf5b9911e793ffc1e9fe88211b28faa3a6f5fd446c9b101c41bb41026ec4f026dc6d1ec4104d98678b5944,0xeb831374148e742204dd826adae8269c944643a8dd09f4dccc392880a6074f75f8935c48c945d4fd5dd2324dc79e4274c139e706504e59008dcc84e3b9d0e0c9,0x3082242290cb8ba33dcd7699f19e879e65d3832827bc013d60447384f38f7042a0fc684420368aa209e304c420dc12040d9d448f709df04e394b888276cd3d84,0x1491398545ce13965ac26bdae56e652368f6327d2dde79bf1e90729ff7d77fd0cfb310211b09f70b181b8373273a05ecf3589ae1378da217b9b88d60810dc09f,0x80e023452840bf40285cd11ecefc6a203880f10b582a68ffe0710a13210100a0f20ff70a0b050380a0304ff95d04fd9e0910a863a1511d4412f09fb020867a22,0x28ec2107b8c2123df85444072020146e691fd3c028cc1ff3f7770a2f014560a27292250143e76a41415e9d44d0288c8d6af04287c210c4cae616e850d8100509,0xa80298dae14be0a5b020847a22149139b40a57014a6d70a4f0525856730a470605218097454a4ea2012359028dcc4c814e81446477e18147e688f62121094350,0x29ad24485398414be68149e042a4b60a029bc23981f853584830424890ff041814b6041496042a456e3f05073105080a6b5b57fc620414cea7fb87f96c291c43,0x854392a20f71014deb6088299c14ae5ac39b40fd19ee150623da73448726cf614fe0104b620828d710292b82081f5814c60a53020a7b08613e808053b83f4150,0x16c2a3c20410ff57195489d0a8b20a991ec647c]) (by decide+kernel)
def stopd8_3:=stops 40 [0x4131b1fab262fac98fe8222fa088ff0ce3fc328ff0c63fc308fe8063451df30634bf4049e5fa085f2fc224517ee8224bf381125d820892ee1747f85b1fe1647f,0xbb0530bb982065fcc10d2de608697fb077d83fec985bec985fa09828ff4130e1f60904c3ed008197e8260819fe80434b74130434f7d880b7d88261ef30294bf,0x1930bf987]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 725 676 [0xf8215c759afee1467189f4cbe825b3981ca342369c123da0465414249b93d1026bb4457c2574ea26850c95d1c3935c63398ac70e4305a4b8d42a69cc0f4210ac,0x69cc41402550403ce6d3981e153981ed25e11a9665a21eb9427e775a23d9df8502a74730f08cb643f244b2208c8f2435caa549692ba0949d223d9dfb4432a49d,0x63eb2f1a8eb2ed2ea29e6b111f11a9eb3ea0a216831cce81c7eea9e5401fb385199d44c03f68c572939d611d3ee226b1e8c98cc0a2159ed1082327d88df9a101,0x429bd37e75814497820a609694ba0948f2d11ecefcd6a3e2351d63df7451cbe6f59923cdc6bd826bcb687765d57d3e8629eb3e94fd620ceeac7ee20a3ee528cb,0x158c63af22051543731a4d894454db3fd081412a399629014b6b5a8fa8d5759f7dd1c7af4facc92a7a35eda3123a91a39dd03824dc4522c94751148c6408c0a3,0x188303e890a55ea3c90104e08541c69189fb6c128615a15de947fa2464b6407260c99926f4a963524a26209cd396c80653a07fe4e310c8fc30ad0a54b2251fc9,0x37c88aabe9a227d96a759e76e3a90dcd793a6497a260909681af91d48237148aafa796be33b4a6093f482135a4e89135e35044eaf13fc8f6dcf9254e18811b7d,0x7a22d943f2e35258932c8ab58c21d2dd1a7a4750446b9bce5289ce4b23ca2a692c98e4a89be64b9a7ae631cc5295871acef464ba53b2c41042a53c2c952204df,0x812a38c4205]) (by decide+kernel)
def stopd8_4:=stops 40 [0xa52ee1b47f3014a5ea01414a7fa03814a7d824014a7dc35a02fd00529279fe80c0529fb0d23f93c9c2ec9e4117730517f31613f31617e6a617e10b309f9960bf,0xf2f31ed017997683d1760900a3ac1209c7d9a0480fb180901d61323da00992ed0122ec6ac517e35670bb043565d93b8deb2a3fac0a527c2142949f3814a5d820,0xa423fa02632fe0202fd47c7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 617 709 [0xe618168e2bed1086396a9f3b7204a3733a4e09cfb49681af92048237163c8d5e085ad810a8d18825a241957a8ee40402d5c504447f2c0443e9a08209db977a88,0x120c81473ac3041020de48840b413bfd60d2d21ecf7dce742d8c16d63d9ce16ce09b4433a3e94ca5a40ed09b46f9cf0b630cf05faca49f711a88675939805af8,0x6883824c923b68de4931c805b99a09ffc16d044d04260747b6f818520eb420f6ba16d604f72409286429d2bf6df4103820932c94e945216ce4551005b781b1d1,0x74af902e1d30485c19a1f7216fe24996816f62be089a533980b4578d7c65898f2659041013993aca02dec8afabc99a4e62b02ddcc14873114b51054408622489,0x77e1082d0c05d79a54e8dd48177602edc1766105d7844ac95d205d582e9c17460b9f3d5217360b970914cc85217260b6f7c757a6b24990b8f017160b73059fab,0x94935885c5851db22017d64407217ce0be3017be482f6d30c85eb977e19ad005db816817a601362045d40179e02f2c1504405e39024b40d3a1766105e1830d81,0xa033fa096c9729ceb208ffca101cad9120d91ff9401fa30441b2a8f40385a5a9741106ca0a785e5880e42decd35c2d1dac41d61d15a0bbb05c98a7d04ed99864,0x337a0824b88d7fb96e9ed3981e8115e088b7eed02efd4f1017e64202d4c1f134e607579ec2fbd3b]) (by decide+kernel)
def stopd8_5:=stops 40 [0x2a2e901fe6ca3fa03652fd007a97ee9007a9fe8270a3fc33d017f0de3fa09cb0f75231fd005597a82917de1017e6900a3fcd3a407fa938fe8034cbd3410a80f7,0x616e68414b7105b05b8828c2dc414e17620a08bb2277c5e8b3a0147f88b8fe8045cbf117145fa0117147fa948a2fd0762f5076147ea0845fa08428ff748051de,0x105145fba1052fe1c47f2e31fc415]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 700 765 [0x424853c1b8d083e211ae9a09dfa21640ffbfc8c25a67cbdb3e43846865891ba7807c4210fee4bd8c4082087fa0bcfefb1881b3d415a2434f19da0966c81c43dc,0x3c47bb4a785c626b8db1586153413bf4414821a8259f207d6150634d29e5d3213108567303d5e41cb4966411aea3aa7b4f1dd5e3bb3ec5608d773d11dc92a55e,0xd991ed0bdf8235c56fa3af050a18ead913ddb295df8a688f703a1322a61dfce52d173e81f5a07bf063044b9a0386e7b8862bcdd37255ee535d2efd4633ac29a2,0x86cd39290c9b4f97da21d5ae37fb9fabbfaf252664b935948867d9891b2b438d77e6b897340786e6e48864d633ceae1415e6e91929ec8ebbfe8c03d5f27ba2e7,0x8394815fdf91727b287468a6a46a0d6720814b455b2bbff8e3eb39126677e0c610e8c79ae0ab390420bbfab663c148142d64bb26c4d715fe8273f61ab27bf38,0xa6b9456734ed1ed90bce4f609d1a6723d5c521c123c48db4962812a6e4efeb4945372268af2e9e8ad27bf55749ab247886cd69292190efeae917748f3cf6b49,0xa22d9aeb98b4605e70bce4db4afb30c30e5a210a7339e830405e1fe0831a3051182db22b71f82845b97042dd29381428943fcb691a0a88568282464b881142a2,0x318838ed9ae7378ee316965a07118ca479cc408cd026c08c]) (by decide+kernel)
def stopd8_6:=stops 40 [0x7f8791fdf17c8a3bc37df17a2da28bf742da5f9c16d2ec10b69762da38bf002da5f9e16d2eca0b69770ee3fc3a8ff0e63fa958fe1ce2da5e8898b697c1cef8bd,0x8b4b62dc5a5b17f8877c43fe26c5be26c5fa86c5eaa6c5f2a6c5fbe6c70fb04f9b1f6372f8bf1697c5be27c5ba87c5ec418ff1023fc3f8fe00be4bf87d1fe1ec,0x1b96c5f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 493 792 [0x330a6b10cf6d108046d5102cdea20442066b51342ad77bc9ae119cc563a12d5051ec8e83109a474a896a27a8805a4b8d4e9d416ca20410ff4d041010415e7b04,0x312a29059a5ac6a29321180c6071895ec8470a18220414ceb490c4d3d92e0cc7dca553da68934e70a85665362bfb0a93f886082951014d71503ce715104627da,0x67a9629014307dcb0a8566536153d44f1c309b47ee588311598955b33ec5de83e6e3a17bb6645025513896bc9ec410bd9e8987b1330a2f0a4712fb1291213c0a,0x40421d14b88417b2a1e32d8250c2b42c6528ff452d9404953a96285e08273296c9f253a258542b329b11051d414f1cff19e527591584644d20dc7eda21420ff0,0x28d412d8968ce57b2c13db34202a0b1e5a7578cfb68cd3cbabbe41789a53107f90e9aefb14b1281929191108bbe]) (by decide+kernel)
def stopd8_7:=stops 40 [0xc13e1533ee21df17e61f17b10a3fa0f9c2ed07c1176d8517ed9617e69b17edac17e31b17ed8e17609b17659b17ad8717f11b17ed9217e152d8bf6c78bb28d8bb,0xe424df17655228bf2a9385d822a92ee2346f88b1fcb15497a7054cbb042a65d801532fd20a997e7854cbb282a65dc448fe6054cbdac2a65f561532fdf1c1533e,0x7451f1f658a3e3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 580 803 [0x691c4088ff9c421a3e26933e7f38eee19f60336c197e11786518a068d8273c4a04819fce068b8981a269a249e25a998f38eee19ee0335c1976678864f8a4e679,0x231efce4c0d1f068b89e2b10dff620348c04c499c40ce32b84c4cd0bd9e8f647b664661824f324d331c267b10066f80451eba9109a1b8621267b6886a084cf62,0x4edce58b22069391bc5ce1a6e9aa6c6953e79fcc343d5dca560683b630ce706658330c739354963486558dd87258f2c2a069980d2f2126181a56681a4e364f0d,0x1064b3a894b034ec21310667811ec351cd13311069583769634a9f22579295a0d0b340ceb60b2198e97ce58d2195eaee680929b963486a1a7a941a7e52caee43,0x8f62103368934e70a81aa6661a9e362bfd4f6217a81a7e01696cd78679908965432cda069980cd305444d731fa9ee4447b0d4b022682069799e22f9622b9bcfa,0x8f29a2681ab62385448e404aa0894ca54a4890d44ac5901684e99ffca5a4389a073d821aae69ec1038540d5708d40d53269634b35acea06a785a58f31c311544,0x108344c2681ace2be22694ce7cf2cab2557ebc98f0b1a410404e65ad280d673479a4b1e4e62b0358cf34828262e6d510613cf62b0ce70e58b258d21abe04ffe5,0x95101c4731334210868b843]) (by decide+kernel)
def stopd8_8:=stops 40 [0x7c7d9600f8fda0f8bf64f8b700c9f1ee19f16e1803e3dd4007c7e807c38fe88f851def843cbf1077c5f807c90fe7c7851f6e9f1e3ecb3e3c7cb87c5d947c28fb,0x8c04f8eb7c48bb2cf851fae8b3e3f4b3e587a9a2cf8f52cf8e1f25813e3e4b051be3f0b089be3f1f1c1c7d827c38fb2cf871fa1caf8bf30f871fa01f1c3ec100,0x5cbe2f623c7ff4f8bb04f851d609f4e3ecd027c7d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 580 858 [0x4d19b544d3dc769ee219e23d9d44d2d198ed052a205a1b808235042fc10e3682502b442668ea144206620b74410549d9888a749ea42a227c90c103882a1599cc,0x418c8e33c10497118b4833e7f72e465b05c7ea1a8226685e031b54c8e387fa0457684c4cc28bc2b3c23b49fc79c59a3de6a08219e47c5645141491ba1504bbe4,0x80a579a84c4cd0bd9e23dc701173848e8d41134ba24c16598219954281180c6123a5523b4460b21539d00bc34f90f711327f0286089a082332c690c104b64b85,0xec96d1210cd6192e73a2b0410451f718ce74568477a2b0427688e74564472351027a847a8c1659862673509751834c70c14081de931d4275fb3bd5a88d710819,0xa66a440bce527261b2502833d6b50a026c420add41428d468d080a18d587a6da14104e745787a48d2d0a9192e9ce96e526a92e5968118c66b259af3dd062bcd9,0x25cf6086269ed0ae5c3101d17446b58f9d5c6221a824474a48b35387499ea16ba47d48b3d59bbcf560]) (by decide+kernel)
def stopd8_9:=stops 40 [0xba7c7fbe0f52fd4b47f7d3851fe19ef8bf8931fdf4e587b855be2f693e2f90847ff0f8bf34f851fe69d3e3fd4bc7f3410af8f71ad7c5ec488fef898cbf80f8bf,0x1766824cbb093105dae0932ecb04997612698bb0931c5dca0932ec00499771024cab093485d840932ec59df0a3fe13e2fc8047f201145fa988a2fdd3e14778a8,0x50e1cbb27b285d913942ec24e7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 566 782 [0x11aed11502cc36dc1b460968a1b0f7101f35c2cb0db30810441fe80374c80dcf34f70a880373d2e7b0404104972a8897108111efdc036bc4b82bda040fa1165c,0x1ae062b99a5447b51c450921af60a60fb2859d7d6911e1539c036fc850ac111ed9890620dcaa06e990269ec2cb820810d4b059704134f68572e1ce01b760c662,0x620a1a821afe0d6b47ae64e7b44095881bb6570388a827d81b8e06655327335e1bae422595ccb300dc306082213981c2a09ed98e24b4135da0862db58999ee21,0x46124efb44a8791276d0386fb80437cc25873cc0def1d442037ad2f0de706f19082a06ef9a5a9273406e592041048f0c0d83219e23d9548e22b9925a16b2a993,0xcb0e50d40d07444f28385c1c2629b9104110d872730c6a681c1e5ce4bd50f21be641bde0ddf0849d59429a212d490e0b01c0e0e035fd280344ccc37fc1bf6e7b,0x51344ce2810870d840707a549037dc889e53a925ea9790952454b72d1020719838bc8344c1c56038889be40389c20e23070f9a838540e1b0268ce07e5372211c,0xca6241c121a81c6e043]) (by decide+kernel)
def stopd8_10:=stops 40 [0xb8bb0b5285d9408d2ec39ca17610a0a3edd04287d94444d94445d90284d90285db428558428b0f33410a1e610a583cc20c2879840050fa0a92820fb0015250fb,0xfa50bb18f285d86f942ecd1410b3cd08ca17656250bb155285ca998f65120a3edd14487d941090fb5c5121f6513243e8a241c7d802890fa005121f61d650bb29,0x274a17638650bb885041f6022143eca0e29762]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 578 909 [0xeaf0a151bd4b4afe99df29c653b23ba68918877356941ab495236961ca1dd5ed101441428a7461328063e2ee50aae216e84f219041025108121205a230691a88,0xd0a8ee1328361954c2ec64d070d8da2a615a22683943f285448c2a12624ee9f23b4140ad03f8f8319462c6351146bbe5424c45dd32476a3e1300f39a4eb1808e,0xa69dca264128109a68cc43b2a8902d15e1529820951ce810398e48ee0af04aaa4447c13be83114926410f18223e1825c128430a9a085054da31348fb440b4414,0x282a22cf94a88ad13313d442102266d112948202db85440bc61882a1429b54481192c821092a08151924c7045529e5b8d5142a10451677219014d38b919a684c,0x151080fcdfdb759bb439348d40f595ca1194c81e47c42d105f81e846fe9c45f12079cc2a5308c6346e32d09d305a084c303a0a1348dc266b91dd14a7b7c944c8,0x2102084c03a3a882a20994636e825f725e925516fed13410a1cf]) (by decide+kernel)
def stopd8_11:=stops 40 [0x7d9464598028c8f3005191f600a0469f618a16618a176180143cc300287d802fb287d8028d8fb5050bb5000a1f600a0e3e80141c7d8619426c30ca17613a509b,0x3ec0149c7d8028b0db005161f6680143ec21401436c2140143ec014b07d8c0050fb005041f6b80143ec014cc7d802990fb2c00a1f7280143e8014a07d8010728,0x60a17660a0e3e4c141c7d941732ee2547b005051f6e8014]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 837 948 [0x123aee1b26752b9c0fc8f8ae73b2247ad3089265e785178567811f20e3a13d622ad634d609204c3b4405044841530a4e3847c987f3408a3e084f7fa61300f39a,0xd7cc26466d104ce75bf5047d2708c8e533be80a0844cb251419a39c42024f10968cc28bc2b3c264c4a0660510aafaca28e55ac079c9a37cfe65045e524a409e1,0x24a1def9ba4aa7dac84c4732a7312929df40a16368c289884a40216e8504af3ad2a1967a2b3c364a8e3cca52322323dd6cf27d25d8f23a6d73dfa7a2620829c2,0x410534e259bd5df2fd31d2e8b25578544c3b2fa5191caf4b75536885080acba1311a1c854350a027772cd1df2989142a46b1b7ebae815385473a098ac9eeb4aa,0x2235690c744e753d2f29666ad211f5ac4cc4d11ab4819e880fcb1f0aafac0e26650a608e82749944b12eed04d620c54f42131c8a063e07ba9fbac5e377a3bd26,0xc40fe3eaed157409d7c4466d2131229a0a759fad0070c4057a6b2a88a1305bf884810a88a08620a88335932999c82684fc86b1209a70a68b755f5a0e9020945f,0x5420c56ba094c3126eb426534af0c4534aba08877a0ae13105b8adf5092a245a61438ad74a1337d689c12fa967ce2d68cda49a37fe78f18bc27d678b7a4f276d,0x401f98282a251bcb4447c31d1059f4c164429ad62666c722108408447c33da7ad9954408531020a3dd4fd038af05a15065be81eea7eb4a6228be3742609df578,0x28110082a13969bf8614a64cd7dffe71d2849aa138e0d309bbe870a8a9b4261e99d44531]) (by decide+kernel)
def stopd8_12:=stops 40 [0xb2c5161e668b143ccb14107c889942eca26147dba2898fbe050ab0e1285dc4b8f65160e36c214a0e36ca081c7d962838fb289871f414e50bb11b2838f93050b9,0xa176bab143ec9cca17645e50bb2d7285d941992ecd14c879a13942ed094a17650654ba2832a5d8fb942e8b14147dba2c50fb2812a5d940fd2ec444a17617650b,0x5c5041f250354ba5c50354faac50ba5d58a1f558]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 451 901 [0xe2810860d3475298d4493b704189a08607e19a534d153681f2603884c29890d41a6bff932d490ed4488107e983f3cd03b4c223e1d5e2987e58987e38bfff239,0xaf9c0985af24f793c8fa4ee83fac5300fe707f180fdf07ed940e9b03e5c3510622c490cdfc485a257cca0ed1082a20dfc0391f10261e95106731050d40fd7341,0x100702a620a88168a9887ff8a0e4447c4a9890a1de5c4d298220061205741fee0984b807ff83fcc2974081ff640be984c3fdc1fde28f9408607f983fbc81299,0x309a00e181e20261340e47da200f9f344201e37f03c4152988059068f20822407048515ca0d1e61d90a823ba2987cd92a20402c1348d1e64991dd3445752d121,0x407c204274ede9880f828557228407cd15345f1220826823e2036101753b5e4b7bc82d09d356b4871116b481c03acc04ce7c7c678bc0e14277b486245]) (by decide+kernel)
def stopd8_13:=stops 40 [0xf65042c3ecd14107d84294107d941160fb185041f7d0a083eca082093ec5aca083eca080953ef5142ef514107d94105fe7d94545d945420fb2821b1f650464bb,0x90ab285dd2285d52285d89e942e868c7b345271e65034cbb087285d9a08528798d6942eca0d79765098cbb8050bb0b9285d9412d2eca08147dba2820fb282271,0x16f285d940f52ec6c4a1762e250bb293961e615650b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 664 954 [0x24c4267cfe71c678bcffe1f8e25e49e0b2d03f6c3bf24d7f506fe21678eec9343310b3da1325e6dc1613230e82866825e444c46fe2204e10231b0a4edc2a5312,0x7636082b7f0a68a6826739cc40dc59728104e7a55f104c10fe300a23e02020663682a0819810208178440ac13b704d12067f3887ef83bddb1bbd22eee0b2629,0x881420962be208e104304b8850ac897724b712c1925e95f731f100b3dfc2a22fb968851f4282dc10ed03f9c08261fd6467d2207e69ce20763690cbeb0c151f42,0x8101d47cb75a94c105340ff33441ffe2bed1007f58415c13467d21c1053021a81fde1020a9882a20440bc182081b819e13105ba0c42049512a62098827915dc,0xc2108259a20fa75341820be688416c1f5e0f1f4bd42b7a4104b14c413cd25c03eacd114c3e9c6f732e0273d5bd912ed496b49c5c8247d099d32c892dc0e084d1,0xc0fbf07db923e8088837841adbdca2b391dd2043ba00e52f22098273401c4094f399df2c49420cea620c61062038206794c10630817825c03c2c0253049703ec,0x20cea6201fd600e1f7646f734cca7709807f580ed25c4020ae00e13ea45d46f73834a77027d45d0384c4d30691dc09a46f735c48ee841cc8414c841ff603f5c1,0x14c420c107f0075cc139d30107b0741f4c110770934a608420fff0841cc]) (by decide+kernel)
def stopd8_14:=stops 40 [0xdc4e2ecd382edc17097638ee0bb295705db8105dae705d96705d8bbb82edc262edc0e2ee5382edc002edc442adc242ec2382ec59ca177d8a17708a1762a250bb,0xc7d803c90fa007921f61d678bb3db8bb0b53c5d9e08d2ec39cf17610f0a3edd043c7d9e444d9e445d903c4d903c5db43c559a0878f3087ac1e61001e3e9c0a2a,0x98f243e8f241]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 744 1056 [0x8675fe5f9f548272989020842907a14d15cd88273cd65375a0735866c9b13e6731fc81eb9821aadc038bbf4829696848f3322ee5422aba70c798e9c4e61f4c48,0x13a89c76ce55ce0525e298cc8c29d13ce93be3cfe65f3650ee52e313a7136493519101e12cd3854204a025173120bf0a92ff282539b42fda142cbd3827328ee2,0x4ef182856dd28a213888adf97e290bcca0b9492854153188f3a4fb24f35c8ccb9215095e4bceee41051cd05f82134473ce164e6b90949cee64420bf398617d29,0x477115efc65fa151b74bf02f9b2d3de74d2ce0be3eae41107455d3cd91f8a65fd5cceb2b997cc92e32a7c8ca9c4e21f253ba9688ad37f904e3385f9cca8481a3,0xf91f59f5b747d79483ccef366c97e5e6d0413985f91e8634e89cca047a22b46fd2fc121e808882cceb2bff3113e88e3e502732825fa0541d69bd48824ce92bfb,0x376805dc5489a107fd76009d9082098820401e801ccd3d59400bb938c6fba5cca68518800ff05fa0102a1380a6828283ce84dd804d90296310b3648f50a0e805,0x9828fd1020802ee4150a0888d05f8548fd400b1830a9a20ad1e3417e15a205a254c3145eeff47b3290598c5a4c6150ad10850fd384c20f5d802764140ad03f06,0x10ec31154168841443b124a888fc0522a239547ea01042693b0109a0447e3275100b457854409521dc4203b63]) (by decide+kernel)
def stopd8_15:=stops 40 [0x600f0e3e801e1c7d8619e26c30cf17613a789b09d3c5d8e19e2ee2083c7d808878fb1c53c5d8be9e2ec63cf1761be78bb3c9051f6e8f243ec41e487dae3c90fb,0xf583ec0083c7dae0078fb0198f1f65801e3ee5003c7d00a078fb0020e78fb00c8f1e600f0469f618f16618f1761801e3cc3003c7d806c78fb5078bb5000f1f,0x60f0e3ecf0b997600f0a3edd003c7d803d38fb3400f1f6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 606 1147 [0x1007cc7dd21880a474a92fa09df006ec15079803de4203b639cceb410400ff1cc1029c46892736880f0a92fa150a8123a884552dc10a88158da20a852a89a20c,0xf407fc7bb2b9c101fb38af1fbc647a25e7a713b3ca2f56e48e0c73ba1301ff2115047280b440523896fe1851044c48407a0a821310200f4d046a2099465525f4,0xf2b301fb153b063323d8c4877a38f67a77c05dc902088aa2682063ab3a280503b0b5d43512716790c110ecb1f84ca26650a0cfe726806bdcfe6510bcab0c9329,0x1cb74bf45e200bbb174025b3b6893b68cd008802ee045451dadeb0e81538545ba2007ec63a5de80bb8efa10411154777ba86603f61d94323f2b504ba140abbac,0xe352a3d8da089a22e319dd410410157248fc4249c323408909a204e8d0098ea006ec0828b27598831003763a340263a023b2a04e2660200f5810c4d1053d0647,0x35109a2006ec4468463b93a81056618284512c61368842006ec3c6845faccaa2125448313ce883109ef44d510609325fcf3df31867a4c14bc3f8fc0af42797b6,0x4a82]) (by decide+kernel)
def stopd8_16:=stops 40 [0x97622278bb0bb3c5d9a2c78f32c20f1f222678bb4c7851f6e931e3ef81e2ac384f17620f0e3ecb1e1c7da63c38fa0a73c5d88d9e1c7c983c5c983c5d983c38f9,0xf04a9f7a8f177a841e3ed51e2ed5083c7d886c78fb3c2325dae1078f9ac78bb5d58f1f64e678bb22f3c5d96b9e2ec664f17658f0a3edd163c7d9e0952ecf07e,0x20f4e3ecd083c7d883d60fbe820f1f620824f1f62]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 491 1152 [0x4025363a8251e1042a20a8900c38069191084aac254e04119c348346212a313129f3de80c38ffe088104a465a238690129b024c7dd018708ffe849aa0c703825,0xd42688f7895f902082d098cfce8009b095d90256e12b3134e663f63d3e89f79544551023cea37f1003760a8255e0c42122fc4838809f34a89ea523202d10620c,0x2985458c4046784c52ce9f84fa725512dfc5a2e6259e5a884b2c269cc2a2deb46a012c7346a68843507debba21090621dc6a215d096182612e0a044b0c257e5f,0x78bc0187094f95c914f427ed4a12b3149493169cf676784e9191007db9e85e9a1357241576dd022334d15c9113112fe79ef12d347e091589895f6dc2a2684cb7,0xdf2028442225ae01af082dc44202bde08fa8120c4208223de93a8323f1022002fc25766788200fb738813de023e12f505b807db9c4095b848ec4c4267cfe71c6,0x55441884afc21a89aa08803ed48496e25f7ca01668ba6fe081047]) (by decide+kernel)
def stopd8_17:=stops 40 [0xbf0090be0090bf0eb1ff70fe16a3f8468fe2ce78bbec78bb8478bb1513c5d8b79e2ecf07a97636278bb1713c5d9a3d38f30d33c5d8439e2ec41e147dba1078fb,0xdce1c713e00e1c9f8a31fc5c47f8a11fc9ec417e10e3f93d8e27c9ec013e4f600bf27b085bc4f8ff13a3fc4d8ff1323f913882f489c717e44e00bf4c90be4838,0x5971]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 501 1205 [0x32210843389a2bd315998e9d736882a268811008811052ea0199d102088017753ea108e78958728091c0207e2ceb740e201f62dc3398928035e10810048e0cb7,0x55b8005f821f65f55f9b1a4406ec2ee5422aba715c98e9c6af40fe6d10a39fcb2210233834d0ae2247ce4880af456e4538f303f3fe6516e3918233d8e73f347f,0xa7931d804360424a8805a4b85440c3928e607a1585416204477d0624048e11e7f34ce20023e5701af0239fc6004d8411be8b0c80d791403edc74d8b23cc0f043,0x800570b45613970a96f146bfb48de29ac89304f797d8546a11ee2a73a15c52e2268847bf710ed2a09624a40496120a82d0868aed004964000e616613053b4837,0xeeac46a21a885b4b60820a1054416f044088106210201608810413be848440840b41510849a2b4d2de2109021586268]) (by decide+kernel)
def stopd8_18:=stops 40 [0xda242bc200487f054aa2fd6647f599105fd60a92fe29c7fe015257c528fe14e1525b980a92f4c05497e8523f860a92dc3000a93dd405497ea000549fe10e00bf,0x9a0910f7083221ce100443f8208797e1041cbf089051eee82243dc21c4879840490f3080121ec13716e16a10b70824e5b842052dd22227d2222fc82427c8242f,0x2441477c4444f90884f90885f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 499 1217 [0x3bc110208811204d1053688024b02689aa21a826264131a6d06389878f7624b38613c41369ee2a0b44b120104750a02ed06f1a88447048092c08420445b04168,0x384d15a0c1323098d9054131b025504c7c90125848313476d109a21a8ecaa268262e0a8804c6daf05898b9a2176010d9096a24d043104ca08812389a5bc40881,0x6d92d0416884d3c284d2c8520668134711c98267604cdc026564264e68ec426764ac4d0c90b899f84cec4b95f9df48770442b1337026660132f12e2132b06099,0x826c60c113270ec01b30609af81344530c48502d04d6c2058816d1002c60c485c1082a09a981025504d5ccc4550dc4845c04d3cd10ad026a60c134b099f84cbc,0xf8aa09bfc0267009bd84ddc1bc4d7c0b4ec4013b026e66828be6e026be116da08ec013b341417c304dbc09a57e856027952026d6044d9c2b3f1968816026ce1a,0x13730620058c1892b47fd209b]) (by decide+kernel)
def stopd8_19:=stops 40 [0xaf6800bf080161ae1002c3dcd04007b840160f7083001ee1001c3ec202007d84a05f840140ff080041cff1491fc00a497e100323dc2062dc206007b840038fe,0x3f8200a07f040020e7f041492f800a497c1000a49fc100323d820008d3f8206007b040c00fe0801b1fc114003f8200147fba0800ff00889f0088bf20009f680,0x2000bf3e82050803e8200107f2e0800fe080331fc5820]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 948 1248 [0x76b24b54b8224078e11f44144a9c2db0be9ca795f9401771df2a29e9cb617c2a001cc330a02ee3beb182fa331d20655890a270a90c65b12028229b42812e8510,0x685400b18408429a08205954128eff2c466a3e225d4088b6888f1206391f1027d121170408106ff0a020504bd114c09749f5a2696c288430baf05944012d840a,0x2bbca06a0a884051caf1290082e075021609c2a30c5dd451daed290b42b39702882ca2061d120412814768a1441654e1851094f42890118c61d1a27d006cc081,0x41713a4c03f1595e86fa87aae03bf8a54158ea31d9df04d05a688421073a3305bfc9765d3f441884fd14ed7694865d02901e3873d1033a7b4b771bbeb4171145,0x445b4123d235c42ae35f05c46647c0df623d8d0208fd6852ca179944c137f98e873a8faae021d0d448a21880e073a8fad0a211a8908045873a0ec2d880b449c0,0xf681f21d451028674d05973a4b2788761f28621342b452c2931d963f10987ce7a7138bd3804964e721284ce4c5715f4c109d3881f10514fc8d12d0cd5311aea0,0xd1405bb2a1114b88b671035d0fa6ea7e8be63179ba01e3a5f5da2a0a82cd7a1d87d0252ba9a0b0a9d389188a9c14e9c6df4a185685f5a53b41689c196274eee3,0x134288242204103e0b0466523e02205342bd05829602c963323e1883e20b82cad0a152a1337f88df4ef5007d67428251269aba229b435d39d106de8ec28a13eb,0x102a1380a68284dd0284dd807e051050a0039938804360a080d9904c147ddfa310755d00d984286223f02623df2c428131d963f0a60a54103dd6a87fab5]) (by decide+kernel)
def stopd8_20:=stops 40 [0x45f040088de080111fc4d600be084001bc108003f820014b3b82340077046800fe080271fc1002c3d8d04007b1a0800fe0802c1ec106003d8200387d040400fa,0xe1160e3dcd041c7b84b038f7083071ee10e0e3ec2021c7d872842fc6ec7f1bb1c5f841db8f708389bcf70860bd086071fa10017c1000a3f9d04007f00444f004,0x40498fa44389f20389f2038bf6838af08b071a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 974 1298 [0x4156f0ab585d0ab38558c2e0745a8533a14a304b2880366155f3b155b2962aae15530b8aa78552c2a8e81d163b1543088b80366142a0e19c58a4f8400d982594,0xa07ca9082a0b04204842b260158f02d0a9b8548c32c513c4338332a158b4be8ec52bc2c408ac384560c2afe157b02aee0551c2c547c31f8a1050bb157303328d,0x444bcb67100f945e296e162b7e00f1c2b7615b73b0562c2b66682c91d57d056bc815ab00ad3850ad19a3b15630aa590a9d8549c82a20159f0acd8565c0cb18fd,0xae98560c215cf0ae59a7c7213681f8ac538c0a5f95c18f8862058d4158f0ac194ee88559c2a9e42ec01b30d414bb0d46a68296e0c4815c76bd0ae180588a9593,0x2c53ec29e6052ccec415df0933a015ab210b3a2963b26221d87c15db20569c0814707213104290b14c32a6af9604c580aeb90807e85a0570c0ad18007314ba0,0x9821504dfe29ce0533cae0d34090aef902be610ae390af785a0aef8480571c2b5e0453042996093d1d82bd61014f702bce15e30298e42d053dc2bbe042966424,0x5bc2aae108542c35053ac29b614d70a3d8107147714057fc02bf615f708a8b9a214d3200f940415db20575d2f0564c2b0e28f4156b0aa990a9f842a5e4d39590,0xf0900b0d8114c42c2e59f1613154160f02c1616070e7a28053dc2852dc840b1089a088bbaec404662ab623e09a2042b1605829618805c162c061991f40b807c5,0x1657239490594c8402c9e42c961647002e60590c02c7e163b0b1b858cc871c9058bcce2c5636030e002fc7ff274da74129073c59fda1be2c4e16231b73d01161,0x844aeb4162b0816d059dc201688104531a822ce6477c59bc0b760a682cd6165f0b3382a2016630ec160f00954166300b05825f508165f0b2d93443b016070204,0x2f830596c0840b398058ec0296e40967e2100b1b840b04235c168f00b3f83108168b34163308760b4381034f0ca60908082c5e10eda0b41805c3059fc02cf668,0x45b0262cee03f85d10ae210af004ec8592c2c3e2d880b498165f08416caa0b238042a0b21804762cd60161b37e80b49831bf5a2394942ca6100b1f843b42040b,0xb518d7169f0b4d82a78f20b158d4164f00a7b840fc05a4c0b4b95c5a1c0b418de2]) (by decide+kernel)
def stopd8_21:=stops 40 [0xd12ed66c7f1a11fcb2227cb222fcb1027cb102fcb342bcb04107e961d12f4208997c1130a3f9d044c7f26445f044cb0f6341131ec113583d820c4c7b044c70fa,0x30f75c10e1f6b82023ed704107e84ac5f2e0958fe099851df99113e43313e43317e682663dc20f097e10824bf1d1145fba1d12fc745616e68744b71d1385d821,0x5c1161ee697043dd704b07bae08]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 547 1446 [0xc0327087c9a16af1ecd8817fa69ec43105429d44804102c100bb4425a9abad17744578ec100cf6503a205aac15c77cf5062058205a9c0525c11d86b808ec5608,0x2620410ff038bd8854402d86cdd04d10202d760cdd1a9a23dad442d7e10842109a217fb41d622d6e11efdc2a2016b3060b5db5e0b5bbdcb78b59b9c99ecaa7b,0x9a73039ee85fe6cf647854499e1511ae2106b0d65b10216d70fb8b678b681085b2cd13416d30b679a210b63804ef0d4d5e5a212d8647ed10b658028dcf16c71b,0x5bec7505bdc2de6358b778b608027605bacd0517fdc05b9c22d9542fcd416e702688a63505b8c3505b7c196d16f68801630d416db06210d416d70b698d622d8,0x2e3e0a82dfe0c45b120c45302620420368171b00b8ba5e0b8985c3c2e16170720092c0b8185bfc8024314d003278104304d8a54407688416eb0620058c18927c,0x2e8e3a82e260a88065702e86107f82e7e5a82e1e688173b1d4170b06530c173700bb417230d41707054173300b978108aa0b818329854172b00b93805c05c8c0,0x5d2c0]) (by decide+kernel)
def stopd8_22:=stops 40 [0x41ee104583dc20c107b841070fb080841f613a17e13a083fc8ac7f22b105f8416b107b84d45b84d420f71cd085f8fd8feb87ecbf5c889f5c409f5c40bf5cd0af,0xa126c805097614229655b40a12ac2050ac3ccd040a13cc2050d83cc20c0a13cc21819761040a3fdd04107f88444f88445f90104fb41057b4105f8410b0f73410,0x1028451f6e820509f6142889b0a1445d900]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 755 1477 [0x41067174b0b9f85cec2e6e0c17330b958329828aa08141699180ba9819c45084738d417476bc5d3c0842004ec0b979a0b93b582b629a0885d1c8ff0b60861410,0xbb5882914090223da110268ef13625b11ec100bc6407f9da7b36902ece42ec62d8257e1fe2ebe20e505b05e2eb613413d81f105d5c9a7b04da1753081062298d,0xaf442ebe3602efe45bda0bbd9002c60c177726886a28f10dcbf7f4ffb8f133d0e7cf62eae1ded39da217730051845dbc6cdf498a473d19f433c426820737bac8,0x8bd790bd5829b417a76b82f46110bcf9a089fdce4960bb980a74047c9088bcd8f7a179702f26d705e3d5f045e2c02f0e42f06007cc0227f749258bbd9a0bb780,0xe178b005c6007cc24cf655055b1970771903e036c2988902f1817bb08178bdb8b608051816e5207d9e0bd33d3da5b3609a0824b4804b7a04f8bd985e1c4b880f,0x2f26463a28433da07042f9620644aa1032188f6d10b49608bd19a0bc7abf1f88cf502efe39e131d88013b001460b622f8e17c30217bf1ae930e78cf69bf822f3,0xff2000ff0bed9a01a389717fe8817d74bc5f4c2f9e420a8404b400ff1cd047a045e5c21d6e12873e22176708224b08f481173b3e5f4c7dc11dead8bb185e9c,0x2fe668a3e0bf585f9c0bef810bf3977c5fbc845f3c027605341109800a1908108782805fac2fce097f9d04030f90bf18007334afe99df17df007c6fbd4353f74,0xee0447c040313211a830264d05a0c078a60bf984d23ed1023534a602fae0267053180b7be887be8a98300e681c4600c2ffe017eb02ff6422fa6013b02805fdc0,47]) (by decide+kernel)
def stopd8_23:=stops 40 [0xc23404759a0808f3083011c6c07b08c0bb0848bb0817e28fb74102fcfb0bf444d85fa22ec805f936402fcbb0bf14b2ada05f95668205f9e6102fec1e61050cbb,0x70fb6870ab08d0e1d66821c3cc7647b083b25d84f45d840428eb0430a5d82444d82445d840488db080911f64d608bb20089b2008bb084011b6108023eda022a,0x1359c2ec81c26c81c2ec210386d842]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 795 1356 [0xfc460bc00bb860cc2181f3b052010fc1312fc42e6080399a012b9002ee182f14606c9a15a17e860ac0c13a5e3046181f0273181b0ee28675fe5f802760181714,0xd905f854182b20058c1830b64d1030ae68306e417e0c299a205a254c310c13b7f890309e08c5a142a0c259a210611c1f8c21860fc2018233b050307601837340,0xc315e18ab0c538628c17e313e189b0c4b8a0c498d8c4781004ec31160621c3106187f0c3d861dc17e30e6186f0c35aa74186700cb8618cd0125c30be004ec0c1,0x1c618df0c6d8635c818cf0c4b817870b91842d36167f05a7d560c3580d1c0c698633c0bc185c7c2cf6a9d4319618c70c61862fc021f90c5d862dc202762fc62c,0xb0c8b850c8788393be3226cdd190f0321640c838640c31fe56863ec22ff189b01f18d8a16cf583208c7b883918f30c77845a7c05a7d40c3780f8c031d618e703,0x1943204649c327e193b02320618ff0c6fb3f464dc183146004ecd058326615a178b21054ea061cdcda0c978464ac324e192300c7d8560313e68073628323e191,0x760659c32c641ff3195f0c838ef8cad8583b42f1e0172700b6380655dac105a0c201168061dc027601192b0ca98cfc650c31c6194f00c538013b02c194b0ca38,0x99c331e058ca18662c0330e08c198300ca1805da0c85818e700c559a14403246482125a0cbf840b699f8ac065ec730c19770cb99032de196b0816830b061ec02,0x933aff059cc560cd7be6905a20188301339a866ac0cd3843346199f011d5ee7e0ccd8cfc5e4c185a9d187f02239a4f88ccb8664c0b59f99f8c97863ac0315e00,0xcc0626117970b8b6982c1913fce208b518170b53a40caba78c4380c4c3cf0675c33a619cf0ce5819c707fcc648c15fab00c4cd0670c337e19bb0cdb819b30c87,0x42f364081ea753ba019f70719f30cf7800ff0cf58311cd140679c1c678c33be003fc33b60a9d043ba066cc233361983219670cb18652c328e191710520c69862,0x82c677cec58d018dfe34161090cf987680682c81633fe113a88433de1da05e7c0aaf50cedb98340e978d01867fc2b418519eb005460420be33f628ad20420286,0x37f8820884050c7301a230343e1a1b02d0e10b19e33b480fc16233f60be342e105e8c8172f205b2d1e34261a0f02d0e42420]) (by decide+kernel)
def stopd8_24:=stops 40 [0x23dc210b06b842160f708d2c1ce10aacb7083111ae106223dc210186b842030f708d061cf00216e10a64b70825a5b9c1852ece2226ce222ec21c446d843888fb,0x5cd04447b9a205b9a0840d7341081ee6820a59ce6823439cd04687b9a0826e7b1a0810e7b040872dc30fe69113e68813e68817e69a15e1021cbe096111ae12c2,0xd3a087b861dcd062dcd0c296e682223]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 596 1673 [0x22b114f03f1d884730050c81cfcb7505127131961e77f880a390c4c65879107427c538ed6ff33f98d6c66ff49dc468a97c83c6081a78625f214c121010a21db4,0x2f4aa3b056b1dc6200d1c4b893c9119189c4a8a9c30744a094502a650250f290a9ce890ee9d78994a672c44b132adb794ef7e4cb850b7d25d33928815ec449db,0x408c2a0b0420a81212a82c13449fca5620c50251cf5f85f59fe8e8af1246502a7f2051a35c68c33f4313f9021d68510eda0b18cb9ba151d81502c491ac60c653,0xd5ea503b0a6aeaf328133d7d4425cb98f6412bf78a51d41680231485082a0b408410ec2a21020bae15058282a67e051855025206304228122bacfc30a2058213,0x521429c7bfaa2ca689e9e52d85008c5c18d2015b3a504969228320bf487d20be55065a2b40b79251695f8ab2a81283046ee410ac4d2bf0cd5d0403e30d4414d5,0x91485f402eeefa168a82df4ea68baf4ef96d0571a7af5095c6552e50871a4a8c314b904156c0a0c44890ec174e9a35e82e5daf882f7170b6daa1bc9138e4a2b8,0x2b2db8f3918d413dc66d298a1d8b9536c141fe0]) (by decide+kernel)
def stopd8_25:=stops 40 [0x4e27da4e2bc29c7f082e25f0c2ac2dc222586b8444b0f720b09720b0b7084161ae1082c3dc23458739a085b8429b2dc2522d82522dfc042dcd78087b9a0828f7,0x51fda2223da222bc83423c8342bc2341213bc2341293bc23420539c2342293ac23415f3ac2341477ba08d0ef68889f20d09f20d0bf082425f841292fe72227c8,0x7ead0af59d1fcdac7f3f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 659 1722 [0xdd0281e3171d8c875597bf4095c834644afc028c8a4ab8aa52cd59533a025757e8312369dfa15e96e822bf0bee54fc678e824224299c330a62053a42688da748,0x3278c0a81631a676868c85476d120593278c4e0ab1208068f268c13be5b15b37284e268ee0aaf22b04e8a9c1599321a7278c815f094ee5976895cbdf264f2849,0x12abb2d1a017ec4462038c315d9420288762402346805fb111a10b416cad1289cca41dd9760805a03ee40a8424f2d12cca50a5dfb6ec1631846068cb47608059,0xeec1680276028146a0c622d854179a4b4fa44c8ec013b014134226514c312140b428816d102d217040a0058c751060b68208469a205a202854423b11ae83b48c,0x9538028665d00d1c05a4854039b2d3234624ada20058c80313342a0a89a15a2c605042b040820058c152bf48d937f804ce04e9182cb4fabd048b90fc0ebcd063,0xdf4e750efa8007301ce8fbc94108100ebcd23e91bc620a0a242ed1002c61e36911a13428446d2e3040b98c102801631d45ba50ac40514e17ed16c9cbd040597,0x12b4e6079f32350403ce6153981e4e48092f2db4e6079eda34731822ae522d1729685688428cf8c39d0a086246d1e303af0280630e8da07e2]) (by decide+kernel)
def stopd8_26:=stops 40 [0xc21008b3fc2101293fd10fe41117e103103dd01c5f4071fd67c5f59f1fc52d111e29688af20296479014b2bda0ded1674af36b68578c7b42bda114956d057cab,0x204f90144f90145fba204f9008b2fc3102dc3102fc55c7f157205f84201166f84202526fa217c206206b842028df084051fee821037dd04207f90444f8408b2f,0x18813e406849f157]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 872 1564 [0xf5f3f06ecc2d0183c1305a046abc2d17c6ebc08420183c194c260b41cc41402079cda7303c6eacd00a8c0782be8244650cedb983756400a192cea10225282f30,0x37ae437a61bcf0ddf81baf478dcb86d3c0379606f1c0de192c906efc2326e21d43d0f0904c643e8e620a0169cc41402d120a6377629a49e7ed0a6915306edc04,0x6820816d06f8c816886b1c378e193b33c7c440822c1bdf208f4d05e9e35864378600732baaf87c0df969e5cb442d06cbc35664b246efc052c95445b06f6cd108,0x2abe1f011a8f0d3d806cbc2572379e571a0b0ca183298033b837e4a5902637e603f1b4b35037de11d8d97842ff004ec0df586f9c52c8a05a0c9f9002c610210a,0x10201d390bfcd82c1bf724d046aec94c8ca38698082092c1bf721b53037fe40b1be302e037f61bd3205fe6fe3120eaaf9b82c1bf73502ed069e356e00732ba55,0xfebe0bfcd9b81f33f04381e37e4406ecc2c6e6c36b61c0b0380e0700c95c8de780653db19ee9e1281636ae06f7c237ae194b0065ee8c47faa9a6837ee163696,0x83e19e341ed616c458db181c1b08e038654c018fae311cea8fa68383616369610201d390bfcd82c1636be1c1b0ce38361bff0e0b8700c2b8e09a9f91803d63bd,0x6ebed8cd03284d108421087612d0e1586d9339e73f60d9981acf054484205e188684c0146e78cab9731039b41ec41c27084d0338e11b9e0366e13440366605e3,0x15b421b09450135f696d008385e0657c18a3c708c2251f10c13dc160e199a0a5796385e058ed060d0b9a0cad84006c610849e8bde3da0e0f83bf44830dc21645,0x1395340b1409408d7c893fcd356c4d0411345fe01979231f4470fd1e0b14590b6202d17c1963060823856010698268823cea2162009d85fe9341c3b0a050386e,0x49838ae39e3b0714c8013b001460b6387a0e278712c388ee7a4a8366e178e2180686cd065ac2100146004edacda2d885b1c330cb3858197829804d962e8b2d8e,0x1689608d0f9a0cb7abf1f8b6f]) (by decide+kernel)
def stopd8_27:=stops 40 [0x8be2e90888df0888484df202f8445b8d7091911ba1052237dd04446f974842fc80fe1116e3dc2462f4246447ead08de2e63f9008b27c809493e402349f0c4097,0xea5f8c28a2fca8c6f0e11fcba5113e884849f45b89f0a7444f94ba227512cd93f19113b19113e27a889e14889f74889f297445ec61f630ff19117b19117e27a8,0x2de10bf081]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 728 926 [0x7c350719c8589a8c9bf4a156c0718c20d6220e1bad8b011bf20b5f0a82da213bf0da1921c5f0e2d8111a23341973058d290b79908710c0b13770b4b8b623762a,0x7bc1506f6c0e3786cec0af58421cc414352d8e2d865dc2ed9923ece85bdc2cb6388e51f40b04dec810470c2163ead89a082269bf496c4a40b778471ad1e0b04d,0x376e40dcf841b3b0d6d86a4c350604c7c0d13865fc8612c2180714d049921341cf11f60bb5871fc38f6362bd60101be70900d9f86b7c08a621c772cf8e39805,0x64530c1c872682d0720cd102c2a0b442b8229b440b6837e6100b440822995416d11dfb6ef52905341bef060af982a0e37804cec240813c320c1c0f037d61bdb,0xde1c8b0af98727c278e40377640dd1a5e0d4b86a1c099181a2b0cc390c2781180b13a6d24c90521c9b0392e1c930e478d860df586f9c0e4586cfc857bc226833,0x701d0e55967c050cc0e538405f2c35057dc3510b414f7341ca70080b4408229860df984d0663c8a618369601c8721341ca300e419a0b13bf3bd4a4140cc58437,0xb73410a81c3057fcd150968841a330ccb84481ca1100e598413414330804c7cd0471c21439ec472bc345e199304d0208867b4112d4f653688417cb3442bf6143,0xd1d8668c039a61ccf02040264668239641438e6581cc702bf614370e618468dc333e0433c120c16c314caa215f7099fb41cc30a7b84666c150388072fc39761c,0x211cda2050214c19b3242081530c40b0e620a5a88ea07019ab0540e35039be1cdb0e5d872dc8168811cd70d4d908068fc334e04381e15ff08d41c0f00b8d8420,0xe1d80739c084d11cd530c1ce30b8386e04]) (by decide+kernel)
def stopd8_28:=stops 40 [0x121fc1223f840912fc244517e1024451fea6e28bf09d8bf09d851fe12117c12117e1210a3f8242147f84187147f3a0828ef1db1fc20ed97e2a210b71517410f7,0x3f804840a7f0c7a42dc02416d3f844d217c1ce28bf741ce5f8739c2ec107397715a3fc558ff1523fa9d8fe1ce20bd2c1ce5e8738e2fc39c017e1ce2121fa1ce0,0x82052fc010297f1663fc588ff15e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 680 1790 [0x395f8b1995424a52a2682081616ca34330141ee9f43354c1cef0e75a8c95cf0cfe98223deba33f2b44bd03aa431214085304b67368ad7e940acb653a897b8653,0x7e4b4025712ce7a60136e7a10b1cfb2a68258e7b8072ddae0b08bd398207a8ecc40b8aa4a2e51ae4d31a20e79811b0119921208204134afc14b0448ca1119a43,0xc12168415072fdae0e1fbdcb78804e607a1f6183a0615cda0a6227cf62259ae247cf3123ccf8e7f8453e14fe12bf112c52c72ec39064734bd89d8aa442cea968,0x3ac0e43b5e0b49d0743c30fa2b8e8588b900b6c74c88fb91a6d0d812b9a0b016d042325023a0e68839de0534afc1047822208d916839d6695f92c0413423a514,0x2dce04f134433cf62f74d0dc2a242d10d441bc4a382073bc07e3a3685d0be3a2e4822a45816d9a004da9832f5e28322d28f3d8e899088220942ca2a51adcd307,0x3981e08565b1d330811343fd03a5e5eed1060e959a0e938d8a35fd80802ae0506fe7a2675a944da085498748dec2a0823504379ee13da09ec747cbdd34101009,0x41d3f1d41d3f0816a8810c41820b41d371ac12d9cc0e3a5e3dc45fe6d9e47b447b1d3b0d4408841ac6a0e9581341d3734421d3300e93804ab0204971a815264d,0x34424cf635236905153981e188ea0fb0c411b485]) (by decide+kernel)
def stopd8_29:=stops 40 [0x9fc1d611a4f85a84693e16a11a5f8fea42fc3242dc5c5217cb463f8cd8fe24e08ab127105fc5a8fe24e00bf5a3485f8cda42fc49c1243ac49c0243f849c234bf,0xd442cb70b50090de0b50090fe0b5dc4f8468a2fce04697608234bb5c11a5fe608d2fc234717f10234bf1fd08d2fc304696e55e3f8b884697c0920469f6012046,0xb5a45f05aa62f82d4713e16a00be0b5004f85a802fc2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 474 1872 [0x94179814169eca67da7b11cda09440a09a0d1522f04160b8918cda0b2a884011a4182c063109a5112d0a08c609462ba224050734165414319850f215a205c2a0,0x12c4029d88a7e500882871a0401f7843b0c285438d014aa23a82ccb4dc96d3d460b05008816820788b6205b3b44119ec2a08ed2328e9038141431a044246ae8e,0xe6318b13be51a03ef200c632c69a240a0ff4d51342fa1a8d4d1cf902820a8803ef062685f41854350634052d94160a28db2a54f6840a66210be305814608e336,0x2cb8844ef808ec44539200136038209d186ed1dda085970c11d804364840dc29b9688410466b0417d09a3052f7661505822685f451685fe208a137a0a07de1e7,0x3b805a60c42b68841388a803e5013a3]) (by decide+kernel)
def stopd8_30:=stops 40 [0x8bd087dc5f0249b8fb009371fc1d7b89f0ebdc5f94ea42fc29d216e1a290bd087485f05ace27cd05a93e16b1765d85ac5c97616a70bb0b5045dc5b8fe16a20bf,0x2ed707597f17a3f8758e27c3ac717e1d6009f0eb0090de0eb0090fe39b8bb05b8bb11b8bf4db8be01b8be01b8bf10bdc5b853ee2dcf4f717a1a23e8688fe1a3b,0xd07593e683acbf0eb385d87582]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 363 1903 [0x20a85685fa0b1b4295414d2bf0c4ed0414054ed102e8058ec40a5bfda08621dc483cad39a00b4cd10ac42028639b44094e68561882a7b25c0401f30623de2134,0xad9101c48050251a0a8ab79040a0a8152649cf624d0a6b86033e94a454a9eda09ae9a20502050205ea8968318146246810b0a811b4aa6500a38c024b2c6245fa,0xb4051b026a889769ec04452db4482d821015a209865b10ecb2ed18082974803ed1ad44d13e51aaba4a09cc127d1469182c6a084cf682a746814a72d2394476d2,0x1d82689d8d44182d15e14167315]) (by decide+kernel)
def stopd8_31:=stops 40 [0xf70c0121eea1217ea00243fc0241c7f52005f800af487f061a427c30d217e13a909f09d485fc44828ef011121fc9043cbf107485facba42dc3ac517e1d7389f,0xf8050487f00107487f006490f60c0121ec180243f8036487f280090fea400bea40121fc00e243ec100487dae0090ff009921bc013243fa500487f50485f80649,0x7121f4080243e8008487f2e0090fe019921fc580243]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 720 1921 [0x86c3b06635102c2a2688100b1344d13441811854424182c0a26884d1054401bf9ea2691c059f476010d8aa242cea20428816d4351082a212544d0a242c30520c,0x66801cc025b39d3766243b028e3a426f6804964a8827874fbd2d1088e3512045b37047b9325d4049649c313b688ad2417bb2d05a3b3be20a47970142c2367100,0x82ce85440d3a091da20586472634c2a2040b43b435114174f0086c3b4150476010d80a6e20a850c40b1a884d053bf72425c10982268843b68215104f0d9f7644,0xc092c57a9ba0b4457a71a46d0591f884028b0644a80444eec0352d1d389a003981682602010d84148e9a20aee4421d82ae2502228ecea2198d4ae2514021b051,0x820896333d9ba55f5774dd98337495649343b9ba5e388ee38e82a296d13442ab2453b0c272c7658fc024b1b84c352c51dc74b9d3a024b14f6715c15e6f109d11,0x5194dd203e09e3682810c67f5109a081f0a8214440b043258334201435079c168280942382e845860b3788402d23cc65b7284d1a9d94052105105093a04a8458,0x1a8a58ba4f1a19e4620b10101159d20a7620a2c6a207632c5c021b031bc62d0723049dd1b3a48e08160125a5a8fca6133df]) (by decide+kernel)
def stopd8_32:=stops 40 [0x1215e7120e3ec1241c7da64838fe0e5485f8d4a41c7b853a41c7b88da41c7e98485e98485f984838fd309071fe35e38bf009051fce80243f804e487f1a0090fe,0xbd20f097e41290bf2c2121fa14690be4c9051fce93243f931c487d024c90fa4c2121fcb93243fb826487713aa648770f4a6487d103a6487d214a62f90a5217dc,0x2b242fd756487f9fc8feb8fe4bf2651fd713297f9920a3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 404 1325 [0x3546789a7b042a0f018119f1e9703d2640f47810f0da383b3640f459a208e3a3e1421e1722a83d16116da81e8702151988065880582b505c198353546a10d42a,0xc40f4780774c08ea09984a4049612683d56107a9c91305c0d8207a8cd0786c0222691672c1486471dff0bc1d9b2059c2620026c5343d3e42f687a6c82a1b1e17,0x864b40813448092c550789c188162688021b2688768ea0f139a20a82d1081eab08762495102ed0775c0f5390216b5103d4601e232d4425a82cae4207a4c55120,0x4a88409b12102268af01ec30201ec30621ebf09a204d1210bea0f5d8427a88415101f1eb71d410055c0b44843d6e1eb303d5e1a88163510810ec1341eaf21105,0xd19a12ca5819042]) (by decide+kernel)
def stopd8_33:=stops 40 [0x9051fe20e243ec108487df4485ff41090ff5490bf22d1fc411697e7ee3f9fb882fc735217eb8e243ed702487dae1090fd0d5485f2e0d5487f56485f2eac90fe,0x90be8490bf849051fc30e90be1874828fe3711fcdc4517e6de3f9b78a2fdd2414778b7a42fd207a97eab63fc5f8fe3ce90be137485f7a485d824828eb2490bb1,0x5c2aa5ef6485ff64828ff84]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 545 1969 [0xd0dd26884b50630a89a23a851863c608d768118350346d0dc10463b041412024b2d4670c4e0a01024b33450acf51c092c2f102ce13694c024b02959521082a1b,0x9fdfd06300c631b0a951080da1123da67d7b101d6e0400fee0dc3121dfd688779507416884152645513bc4267b4025ba13c262d3981f2e150402e3003e610982,0xfe82eac7455dd92206fe10319dcfa27c568037f093a767cc13855fd2dca277da3dbfd0bf009bc1bc370dbd33e4b102258215109fddd68837b444b08cea60ea04,0x985458c104125c68c310805c30527fdd9b4402e142a210810363510af4d19f866bb44083981e14da21db46bd4a88409bc5c037f15e823fd157764888d181bf93,0x133fdba225b4164b1022145a094106ed923a05865db268d21d7642ba548e205871882a0889a29699821db448c6a205854160b41685f40b182e8afc40a090846d,0xd04aa2258d44210ae6c4f9ec48c04]) (by decide+kernel)
def stopd8_34:=stops 40 [0xc2165b86002167b8dd802fcd21196f1823fad38fe562b4e5f958882fcac4017e68554b51553ff2f5694554bd1551c5e8aa802f4d0aa96e7fe3fad28fe2aa20bd,0x417a1be38bf0df005f901c42fc37e2083f437c78cbb0df1cf2ec21c42cb73518a5b9a10b107bea10b2df5085883dd6a47f5a9105fc618fe6042cbd340042cf70,0xdf2032fd5147f8c71fc37d51cbb0df3d12ec37c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 535 1989 [0xa1688023421031ab49dc3b0c828a0c265bc48c3de1ec168219f854b46404a02c0405008a7762d04b611822b45b14184cb7b4f787b05a0b428a0c12de14f7ef01,0xd5b08c59df005dc1fe71a05b44835e15259df005dc1fe91dc1246121f4188b60a05af68817184c7e20ee5b12a681682830996f3de1ec10a8295050620a880b1f,0x1882338267896c3e196f2dbc682a23d8cb1688f61f45bc0442902bde02ef014228402911f853042a09413ff8030e11be5a73eda221113428e9e918be43e1826b,0x237f0a8900cd9a23d8d4168ecef82012ec2398169fac01cf3445b3dfb8620286e18119467506338d02551029c402719a731029c401719a73682c2a23be84218d,0x306328d1cc0b4fd6027bf70a87185440ce5b1009cc0f13d9cc453d880f6826fe514b98bd81e150240055604812fb379ab4cbc43b1c6d3e0854e65f6]) (by decide+kernel)
def stopd8_35:=stops 40 [0x20f19f638a3c65d8be8f197631e3c65dc41cf107d808839e7d8e78e29762fa39e5d8c78e79761be28af0df9c5f9a0df2fe32c7f5ab1fc37d6acbf8c91fc80c7f,0xa009f17d005f961072fc69c771a71fc9a47f09d884784ec42be35c7f4011fe3547f8d31fcd0c796e31f1a25d8c7c6797631e20bf8cd1fc63c017f1040f19f602,0xbec6d9771b23f8be882fc5f4713e2f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 484 946 [0x4d10541f6b0209e8dfd2f6b52db40f47369ec0ed04e60b682237f05a256c47b0ce607821588345904242b40fb395c8f92f34c91420a7823f69796be6bdbd2e4,0x5eac86517d4bd4403eee239d44dbab44943b0ce66c520fb98d8a4e603ede69b9c891cd0ee0ce0a0b7ee3cc3c7d5d464a4192f3dc40f14f84c4d1927308fb4473,0x61886a0fbf8168274f17677c408e9f8310622fa91f3f0d4421a6579ca33690c403ef6239d44219e5934a3be1cda0fb7807dcc21966985488dce43113d48f9b93,0x7bd3241413173467e1820b40f3980fc187dfc07122620fc3bd82d0219cc0f69ccb673cf60b05c46b52d3989a6152203da6e72079cc07e0c5b0997d499b4884cf,0x1254f61ef3369014b3f9cfb44203f2e1f9311c1d9df3a8843f1e07e2c1b9546a0420c420295b4225e8be2e61e840b599674699208ae739cfd820c9783cfcc3da,0x1cc]) (by decide+kernel)
def stopd8_36:=stops 40 [0x400887f8e28a2bc714713e007149fe037f01c52be3a47f8e71c52ee394714bb8e31fc408797e5843cbf4c21e5f8010f2fe3847f1631f458c7f8df1fc5f6374bb,0x7f1d63f968828ef8812a5f9a2d10f72d1041fa69a3fc44c28ef3110bd3110bf011051de300443bc044a0778088c8f70d10b70d10bf0c0221ee180443fd4442fd,0x2206a97d5a217d5a21]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 568 2022 [0x864c6d119f685411ca091310a3f70068cd106080a01cf22fb028532f7119d7f30f01cf7b28b828073c0822b820ad4f6039e05a6b9efcfcc3da7b01cf0d441e50,0x3fe00acc7b0066cd1391d00ffb582063016734111cf03cb6d07f0cb62041413173682079ccea0780286473683cc0f5a8ce8073c27b372a8d423d9544530a871,0x5f28544d1081609df688a7a1982c62405c70502f8ce33ca32ddc66e803e200bb8efa67fb88e38e17c54f2fb323e2f2ce2a788583b1efb42a399bda025d8e32d8,0x1cf68e396c03c32f71615102d50476012d9a20be5129eb1694141682ce20ded0bfb9c87679a02e386db4643a17d02c4a0a017713ea3be53a206378ff41058608,0xf8235da207f011dfda138e00c38ffe53d9ae08030e3ff86084da7b0a8807273428d1cf78d996c03ab2f7d70a8812a0c7253448da159821300edc188073f3448d,0x486012ec011d846fe150402b7004860a82079cc2a200ccc9504040f34420c402750630100f7c3511467b13de019382a1430a8a5b0501e021e4730c401839a28,0x37734110]) (by decide+kernel)
def stopd8_37:=stops 40 [0xd8e195d9768063fad88ff1e23f965af2f63bc7f881a65f843c42fe3b47f8110af882051de322083bfa441077ea885fea8820ff88a8bf37f105fad68feb5a20bf,0xc7f8f51fc70c417f1e63f961c32dc70c017e3861864f84e8e193e18657a4d86195e97613a57a4d84e95e97638657a5d95d8619365761865d84e95d93613a5765,0x27430c9f8f91fd6d47f8f71fd6c]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 326 2003 [0x13440b9c116f0403bf073d9c7fac01f0d8fb10819803fd8304029b005ae109944182d14701cb0633a01cf09ec46e08826b9a03c2a200b8c6e807cc21304d37f0,0x525e0247804f6352f896882fa058201ed82a081e736887f6d7cc81e0806e635c19cb601c981f577b88b66ed05a084c03ff00ff987fbc550403e7341134147b37,0xa83fee045504101ff70653c041608625a897304282a08822e6814d04339b4168273105008633803563604c1006ac219e47c3d82d052a20c0057027b043981e7,0x15042a2040f39a1582]) (by decide+kernel)
def stopd8_38:=stops 40 [0x713f1f63f84eadb93eb6613a4f84e9b993eb6213a4f84e9627d6dc7f09d9c4f9a09d27cdcc7f09d3732fc274413e13a20bf5c13a4f84e962fc274013e13a00bf,0xf2f40057b23dc305796e1800579eea9a00bf2c1864f861ada93eb761864f861a0193eb721864f861ce27cd06193e186209f5c1864f960c32fd6ec7f5b91fc30c,0x6ea20bfac15e5f47f8fe582bc41fb1fa3f980a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 402 2046 [0x11344089a00b9905444c05a219e530f60954100d9c86314219ed038255042a141689a21344210223d81413400730034614183ffa4c4133f289d5c0438a544e84,0xd0013b867b4dfc1682151341134402046d049a003170cf69bf82d05a268840542040a3d86088aa0854280854426802e614182118a10cf681c10c18c14a880a08,0x2e63ff8030e11be7b10a92eccb6f1804b61d820b88aa4475185f3be00bb90d4499c116e63b8c4ef802ee0236690d4109a05c42abb310a890118d44d100856824,0x18c9bbc135e24c5de219e001f6044f180486099aed04312367223d788ba300c9c7bc30534f69caa20c267180]) (by decide+kernel)
def stopd8_39:=stops 40 [0xe37990e2dc0321c7b861c5b861c5f860038f70c0071fea0717ea000e3fc394017e14e00bf11b0038fd3000bd3000bf300071fa6000e3fe40c7f9011fcdd47f,0xc5f006438f60c0071ec1800e3f94001c7f4a005f053802f846c00e3f0c001c7e180038fe0038bf00b071be10a0071be00e0e3ec1001c7d960038ff009871bd28,0x850038de007071f40800e3e8b001c7f261]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 766 2059 [0xdff7f71c79ca07e215c415106b0102324012f130e7950567eb1134f7ee2506703acffba102899f8e022017e0e025ef742291ca22044204424526039619e0b7f1,0x8801a30540cca04c45043b02ae44536890203880a4768101e10062f274e8d719ca6bf5a35c2a12726732b9990ed32012f342c726852f13858489d3d34005f838,0x2316683e91fe827df78e916d883a2caa68534764744fbce9c981fb38ae0af37b4012f1338f9ee7a02f09e6cf663a025e3a29d6d23a72d93f76829a6b88110ef6,0x4415b66202f5321dae511806ae7dd547cd2322ec409df47fdc606ad829d35d39d3bd12d84c138544151087613e8206315b10a0cfa34f4921db640acef710ced1,0xa08691817ba712d8034612010ff42312ac6843114c4804dc8af4e74b65b06729a06037bc74214c614b4db12013720b77dc00d5c071a2889105d08568511bf5e8,0x341684d14c188cb6d0520414e831808ef0807240918833b8d070400c182bd3fd0068c518339497a77eb42205c123411ee34805fc82bdd62f26a3804db5880979,0x6bf5a11752518097bdc4a5b425f1220995340f95084568025e051f4ab58009786f840791d4d62012f00880e20a6a48ed0203c21a7ca0383c7518b410423d09f5,0xd1916c2854f70a8d18b4b63b00d5c51db969c11545ad085b25d03f88ce9f3acca78c159d11fbaefd4736c0a5b014150159dee01f42621291881adc9cd719ca,0x116da6c631a1deb1b31d8746228cd6]) (by decide+kernel)
def stopd8_40:=stops 40 [0xf50b7a00ff94a001fca2817ea00503fd408397ea1916ea1917ea00323dd400647fa808d2fc3282dc3282fc328007b865000ff505f65f981c5e801c5f005838de,0x6f4bf5020bd500051fea002c37d400587f9a5000ff0855000df5002c1fe314003fd400387d825000fb00a9e5f8de802fd40de803fc009c97ea0009c9fe29a00b,0x2505da81bd2fc4e47f502725f8a68fea1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 938 1341 [0x9915c8e108380dac009b883fdac04823d6c5e4206f768ae1f1df3131e4b2fe8907f82da35822009ba5c101310e11dbe0e7528b60241ee20eb20b641ce083ec05,0x823c200dac3f6e2e2586943cf3eeee49fe85e89a1108f8846c422e2d806d62113013ca7a674268233c43b4bd87f9b406d62103108788f1989a07c67908597f4b,0x2ee841fe2d8bf580ff9a7b8f1b85082999ac214720ff12214320846c422e084fd6c1213b06109b9a109982782425e00dac10958849cec3fc413cef9b0848c5b0,0x4859c42c6215f1ef2e16d6f42633c402b3003fe9710801371ec78ec042b610cc45bc862442aee7116c4412605fac854c0026ef7214f2ee9fe41fe0852c81e4f,0xf583ee431eb6431648861d2e10c181004dc0ae7499c85fc89729eb0b6104985ce5b4b0b32eb5e9db910485ac10bd885dd2e8215f7b809b885cc42de5bd110b58,0xc433ea6730f6c093c9087eec5a4b09209980b38b60213cd8012791ee3c016703f5ed632f2d90ab8841c900b39a88f04d04866c185ac82470059c10cb84219333,0x80457384c0fc9790df835884867dce0bc215f023d83efeeae437626d0d81f68436e086cdac981f88576828de0435e3dc502e721ab0eb0fc093c02ce110d38868,0x608eb661802ce39e134d1054400b38212b0cd003360148990d38217f109384059ccd04386441be0868c8866c42ce214b429207c20df0a1121102bdc0f90b18f6,0x856c426e279087b9e1291980c18826c41c63590e7807fc842021cb34121c3060f2995f4871c091c21ab08059c04306e7084cc6c2139005fc412ed618425e4282,0x85a087c77cc4d3f4485ac5b40213d6d15b51d10cc6a2443be21cb10edbdc53d21d713211316c874c3339c1682002ba58820e310d990f2b9575a3310059c430e0,0x1e73414243c6f602750dc2ce407ac30735f0c270ecfbd6225b218b10a181a88f110df8f7420846c4206972d907381108410739374845c2fb7ac07fcd3dc78dc2,0xf9fec0b2960a40883c03366644160881c440621e309a2120da110ff832149f690843f604887dc7ba0982090f9887bc7b47387b36224d4b88433d92e3f21eb342,0x443e4022443668056611402fe01670440621ef02821e70309c8a2097073910b80acc909b886405fc11098059c00cd8e790ffbd80b18e61e13f7682f09e6]) (by decide+kernel)
def stopd8_41:=stops 40 [0x6c7ed06c5fb26c5bb26c5f866c5b866c5f8dc802fc5a4016f88016f88017e01517c01517ea0517ee9417ea2717ea1617e69417e10aa0bf5160bf18a0bf5070bb,0xf003ca5f860190f72c1801ef283003f8300dc7f06a05f861072fc3322dc300647b862fb2dc0322dd54c017e006bcbe0035e5f806cb0df00d8e1f6080363ecb00,0x1706007f860198f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 1052 2184 [0xd9fd209ce52da05e209826b8ce09ec2606d15442cf0986b129695105b2a460250a1ee5c3e330405080b384746195e31745ce2b5c06bc18ee01832005fc501ff2,0x48dc1de668ccb60213cd8010b91ee3c01670514802ce39d02f67802ce402213072368aba0919b58266082a5e6b0a020b50243a7b885b19e20159801ff4b88423,0x929e3f7e80978410a55048ec1dee400978202c2d0a2f0acf0320c04d0866ceae040788e025e168b9da31d61f810b8059c298ee321da6730f6c085c9002ce27a4,0x388208ccbbfc891f83bec4f1280b46158c685008360015c1fe19c6b7ce052d9d4480c84d009df655e58a41850c1b602fb8b6e595a163c7e50012f5b09bbc0f9f,0xc205ccf48c16009b8a77c2787f92edb2d94447b0ff28cb42f49d8d41b61449a20a8802770519a0024f024088110280eff0a1782d1df776c04dc00b4648c65a05,0x103652d3c7e009b93f1522f134a608026e2fd0ff2db04009b8bc4480805de00abd1f8026e3d86a585a6c62974d06da48edcb0a85665369151d4424860f03473f,0x5fc206558dc739e47ad0594ecbd66fb1c10a082647fae5894f6447d1c7e1a4610ec0d74ef7dc4146a0a82d2d82c9f65802ce6621015989521a88491c1e0e8e2,0xa696c4d121d829d8785920a5b104224b8840119f18d42fd52e2d0cf4960882a1c771cb403061032bc035e139e3b27d9600c18d744cc4551146013b9239664628,0xf05fd7a6bc03e2cef802ee47f885f712498e79122ec1210810410f0f0a169ddb4108c63b6d058026e10805004b640d101370a3beec6a147588913696da0b0440,0x2c305820a80ba6f723fa5247c16d15cb681360bab6805bb0f88250bfd25c40b19c761e2e27db15c5b4ef802ee47f89d2494c2417621621ee03af76083c4c32e3,0xa10d6240208ea270177ce52d91e998bd07f9ada251189412da16883a0fb850bc6482296c114138541021247621021465d1e802338a233f46547c134570440d8,0x411402ecb6c4b67a1904867d148893410fb42866c68f6d25825b2884]) (by decide+kernel)
def stopd8_42:=stops 40 [0xee19316e1802635c3502dc300a07b861072dcd002fc310006f803692fc2f4017e1802c35c300587b9a0c00f70c10a00d70c02c1ee186003dc300387d860400fb,0x300147b862000d70c00da4f70c17a00f70c00e1e6181003cd706007b860198f70c00794f714d0c00f7941801ed2830035e506007b8601b8f60c0371ee1821c01,0xc20bf5c18bf0d98bf1e51fc3642dcb062dc3002fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 1031 1892 [0x3fdc3e2232f119585704b617c760cc844c55134403cd68f25a2102d0611939a0b0be464601ef85403236b414f17484799c478f667d908c7c88b9c05962fbe06c,0x21171af9677c017723fc423437b83c7e8e119f8769db48ee633908de5119da5888cdc2d054445d668ef9e91053ac9053ad821024247505a12b64666684646143,0xe413f7682e0b23a96882a17d033211f344462e21bf21045de079c9110408a0c108d8840c2882ac41d6209f0b2d8468e4ed204446363dc83ac413e1ab9d94082f,0x42fc7e82a02e9bdc3e06f19b3cff3694f3728174def1c2f82cefb41234f11a5ada0c51bc8848308bcc210f37a3890580db691cc8850235060b29e3b96d0be464,0x4046711ada58a3f6d083f86679fa6d19e6a4046704199996cbe20b1344021592084bc88d5d1e217c7ecc82353344216c16804671083842fcb133fdd98b682edb,0xd987f91bf81e134748ea0c7724b4809e415e8eec237b16c08ddc46e60be77c0177208dbc15105f477eda40840b9646d6b688d9c08236317c10ac2660846be2fb,0x828c152cf9e62448e7c6ed109a027988bbc4736411cb88e4c20c40cb408842c0ed988e3ca799a5a48e2c470e11e430f1f88e0d1caa52d3684f332859c10ed58d,0xd6188235b026d88c0c10af9a114581f720a30823c7467208211e188efc477623b724221174476623af0ada16475623a711d1933441464220ce9e200bb8ef86f0,0x4a409b3a4140bad68139da4832091af82f8ce08b647a6141f570660425e23cf16fdc8c5c8112c22df34212315423cb118590efdc3fd026d88c1c5b23c66437e0,0xf591b7883bc476e23ab1bd980b239347b33ec891edbbe019188e46f6236f046c6235317d0bef81147884cdac0c8c416620ef474d1982d9901f231b11eb85a470,0x48d9c20585f0664276423b23ef4b23d70820f3223bb011cba3c912fa7611498213710878482dc41e66677c8fac02ee447ce10172c8f8c88f7c05fef854032312,0xfb99cb11223ef3423e30b5889a1b91cda3890b3679792791b58163b00d8cd0484fcdfcdb239940825b14b05a0bed116c8ccc088f7c2903ee11d487c8fcc46560,0x10821023b096482e241334f60883fd1d4168903c3ee4816240716c16120190247fe23fb24a89a6bc2a399e64165b4047ce0c1696c1402298850c20b96267fb91,0x16c907d2d00a3d87f91fd84960bc1047622d9b04210826d10843b241b0544d108]) (by decide+kernel)
def stopd8_43:=stops 40 [0x6618416eb8316e1b316e18794b714d0c5bca0c5b86005b86dc5b860872dc30a2fdd062fc305e97e1a716e19612e19616e18214b70d60b70c30b70c70bb0c08bb,0x9600c8f7125005e892802fc01c08d3ec10008d3ee804697ec8234b71fd005f957802fc00b897c005c4bf0c28b77418b70c30a5b863692dc305e96e18e1661811,0x1480323dcd00647b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 1070 2312 [0x879f935416812d9428b18b761f140cf289af05a39280a0ec3cec92a0b4529e734f62c85f2b492d3be26c5c148c028c11b2bfc00c8d318822d1ab913b30b0bdf0,0x43630282c12a169a210f47009df9d88149da13a3b67c68443a4cc875cebd2041e86278b2d9df005dc8ff13b072c7c8517608282dd836c4404a80e7911230741d,0xd2dfc9404f307f954b29d9222d82d25942102cb8c659352008a629d43313cf14c42134570440d82c6a2102c572d8d11a80b2ef710cc4f2c532a82c2a20bf9188,0x967fa5116c165451f73fd41d0b6c04db14a394eb86905a28b8802ee3be52da0be3bb72c500bbbbe21fe5b19fe52275e402eeef93c2f8ecef87ff0936c4bf8cb7,0xa6c4bd46b136c1719d08477c2a15a14d88a00d5b20ff116c170126707a7914442b6c96820eb0be906330498c1e96278a1396d05e74518800a31df11651018de,0xc5d193e8aa9d41a4b74be2cbf44ecc6ba5ef86c78210c064655db6191f8615a14da0511e85437126b07a983fc20dc8a0b288ef883fc9f906da058c05b31450ec,0xe02902d4f4b68521a32f82198420577c3e220b744e245f1144912bf0acc5124126f07ab921d9574d6322c7718213217d1df280bb91428ddf36bcdbb25048a388,0x9aa5221020b042f9df17fdb8fc412b605680b2ef70f88de815afa2bdb113cb093983d6c8165deecc98c13bf5b4e17cef802ee4bd415042db0585f452f8288a43,0xa8810b51a4db68d22e32f821181004d810bf4bed0114c7bb2c009b53b7af2fa992213cf093b83d7c02298211ccc596ca81578f16268804232417ea2c7a0bed05,0x129ad2b8a5eecc4417c105b18c305822102681ec601402082204a310484bbb602d0542b48f6899b46a077e4105b3c644b5a689179c28244c306da696c4104533,0x4fb82204405058c7e0a004dc8d781ed6110584749212ec4d3dfb8d44210026e023e475889a2134f7eed102da3305202f826890901183c122471031885a3bfac,0x1083ddcd0476012d9a21026861c198e20c401f4a9803992134b675ca023f7052dc08ea7388b6774a9745]) (by decide+kernel)
def stopd8_44:=stops 40 [0xe6b80323dc032cc7bca00c8f6940191af280323dd3322dc026646bd0645b80a0c8f7107645b8035564799bb806479803c1647a89280647a89280647bd200c8f6,0x940281be9a817e0135037d6fc017e60200bf940041cdf007d25b8d3802dc69c017e4d200bf001ea5f000f52fd9082dd7322de5322dc032147b806470f3040191,0x5a817eb7e3f9808fe080503ac050cc77960140ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 849 1935 [0x87b2911058ec1791518947dee9128b80137116d88b4cecea73eb1110af808a8c42e60c4009b822d77bb4166f10805024a36402208114fa390b78853c8b0253bb,0x2142d01155885edac5e2d0096c77dd8129387621f4235e93b25234b8b041022a733217710a985e201e3801773b0402d5d8cabc5aa683fc01373b683ac104135e,0xd8104a604a7e37120414c1253b0ad004b657a1dc2a5b058ec4129b9a0802c66a1129981608252f0330440242ae40b102040885f9600b19a092958170be20a102,0xb9c42f82c955cec954c2d0ec4d68408254f012d904a6e252f0b14012d840455e21836b1477c5882471211ad07f9d4417caa12a59a5b254712a18971080476012,0x68c14cf70cb7b440225d84a0137042581402082d0488fc0dbf789a08026e29b4770096c150954c5505c4090c5922fa112f76615147b44842022b333218710ad,0x215120473b40167022b800e625e73c79dd28cde321323ae6002ce094ac8234f1bd6832d80cd81a616c5c068c00d195b29de52074eff7375cc08d2c0216c863c8,0xf1efdc25630cc255f08146b85416908475d22810411010cbad8a3beeda0b417c11a84088956d284de13d7c93d341628be88f8610c9ada682cb62d05c11e7b4a1,0x867c1171842096084aee095cc3340b0c256f0d440a8f862682c256b06204218cd34171e0b10d448311cf9777c804ee256728e049e094cd2c23571bd62688024,0xec07860167c31c95bc4ad6094dc12978944c46c622e711a9a58b00f0c08115b886adac167c4bc47f688422c40f0c11fad9b4161846be67169cf43ad996c13588,0x95fcd1a847b0c412c14035604115c1398049ef69064bcf75cc3c401cf0049ef6182c03c320167c04ad612577338f3fa4f9a5e4495]) (by decide+kernel)
def stopd8_45:=stops 40 [0x4f984802fe500146fca7400df002e65fca0070fb940801f7507f0150bf0098e1b60802636c026146f804c70fb040131f603815e03817e1c200bf0540aba020bf,0x80083f4008997e5663f802b32fe4147f002e65f4a004ae7d4a225007d4a0070fa940801f528b003faa0fd2aa17c02a17d280543fa500386dca0400dba82f80a8,0xd16007b960070fb2c0801f65]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 789 531 [0x5845510823730cc2a08ecefad444f45b1db41688112c19a092bf844ade07f1e1f09f584961c06c98a564b457ced92c18aa478efe8a4c57f96e244305331b6084,0x620b8f0830c8104963c0b40823b25a32259f06105f8256f011bd846b88962c0b41f524b36d60fc4a403c4e26129d9046ee5723e0db10a84b2e2593254258f12c,0x57872d88330fd0fc4aba37841763a825160f8f04d007e4a7e108e7cae1310807e2ae6e2090618163b096ac9a12b588dbc220bf02c25a701f5212cf8310210c6,0x96cc6e13d12e58761da12e3844b860ed9688096fc2025af204048e60ded096ec07e4b6e1085768842bc322496cc4b5e1045b100f119a0947901f261262059c57,0x11d195d0857864484c82eccc42ba3720bb08d411d9df4d35d344210824770cda12e391ae4b7619a058d46b2431354d7096dcd2db4413114c10541043b0c42040,0x978c4ba64225eb0912f383b64125df12e7895dc475651c29e24bc6684bbe32251325db07e4bae15c15e6448824ba625cf2126184ae603f25632254712a1823a7,0x81072613130784982c4c0e45b1084c0625ff20a84fdc484d0952c11d988bdc5304086bd6d0882ec0a35c48bfc4bf625f71b9ee2417625f312f79208ebc1b8210,0x7c86dc117f8982c4be6023c32040981c4bde08efc8426271301808eec88f21b304c4625ff020b91db96b6a84c3e3dc262713118110844c3e052b620261b130b,0xb964c563d89ef23fb47f4c762224f1121bdc53f880f9709a471a88098bc24c5609829a0ba32215854108c0c21445760f70504b83b10209e2d1584e5c31117d90,0x39cb6d35822104498bc01a5ef7415041040434ac4b10906205931b8ea12bf9a0631887bc11ff80d276b042633020991fe]) (by decide+kernel)
def stopd8_46:=stops 40 [0x57005f9a0190f7425005f801952f800ca97e3ee00be9071fd7047f5c1005f960028ff001fa4f800fd2fc444017e176009f0065a5f87d802fcb00586b9600b0f7,0xfb040041f7d0017fa8017e1e600be1cd005f801192fd700586fae085006fae0070fb5c0801f60330a3bc9cc013e00784bf22f004f917802fcb5c017e00664bf5,0x340801f6301003ac0122ec008586f801070]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 692 844 [0x20588c1d2e210544d0901c6b1083b4090621090826196c6a26a824c7e4131b812a88b64c760900c3368437ed6457e20f7086a13198083dc090f9b5a2fba14088,0xc4212682c1109a0891879dd7520808814ed2053b0f9b021254413218058080a011230b3b16881059df415058223be830445b682d05a0d62021f70481e1082581,0x720d6ccb6d1025b682150928c9008eb66d0994c47a6198d4264f0493e35813258b65510d40f9f2398124b8116cdc2647082108e71caa11e78d620420c2643020,0x9a5b125890505445510846b8496e19a93242a2101042a2042120d88c6c20c42081696da0b44084d092bc247ae2ec941c9624412388995c0a05c092acb585424a,0x6696f24c320879c28999c0b96044a6265f1bc576c9333849a20a88a1e424bf0cd58f28109ce2043cb6098a8786582f04b67bc3e89680998cd0997d5f5788132d,0x31c4cee26735b96f4b4266f73933584d2d398f6a4931990483e04150414b8b4225b16da08805a23de498e410f5912c444ae26631cf2ec92be6e50f2090b444b0,0x910159910d8872c134190899fc2267b0132b820c7225bf0878ac27de0d9726f2212c3895ed6fca2fc953c0ecf824cb121188f6c463ee7028442e21c773cb4e48,0x4d2e05820d62040aa584fec4cfe54f102e032269680d84d26268f3b065a261905c4551c27ee1099ed30cae72427119189a2cec9a1c2261]) (by decide+kernel)
def stopd8_47:=stops 40 [0x97e35a00bf42b005f002ab2fc013193f00013f00017e17200bf0025a5f0012d2fc23c017c7d63f88f8fe23e00bf007271f66801c3ec07a2ec1001475820138fb,0xe00bf151005f8b7802fd0b4017c19e00bf1b1005f8f3802f84f4013c55a009f0ab005e855802fc4f4017c55a3f956802ffc002fc006997e4da3f9a26d2fc0136,0x25182f459c017fd8017e6a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 851 2470 [0x2f0348aad8501c2f181d58047b6b677fe0752b29f63f9e5d26e4ae9962e01d58034fc904eb047b1ae90845881d5823f585bfecc1046f420272440504d6d0340b,0xe0cd3593a88495120c42ac610621084adc038a1e9140b3405470811985dea74e7d2be573806a1a3a4329b4862008cc27278070223235c580756011ec103a2dba,0x8704bb104842050887d3a5c168ef83b0447bb60800e610a85f22316ee3fd7f38999eca2020b14da488a0d9d87d1a5ca7882c2fc46827eed35e2055cc082c2fc7,0x28157b0a11843a026a4401f47e4aa7389a7b09c917eb13dfbb41647e21341146fc8b48e9ac89a0a0f921d820507c083eac209d923a6882a210ec40900b689a08,0x23ad05b102916dd8b4af1014ad5b10c158b090353416181f6614189a2b618813b068c5bb8fc54b89ae22db49055fc284e10faf210146f4bb68cd33968f18d440,0x40cd1e9134125af7813cf7ee0a04104e691020a42739ae2b3e2d884d1581eaf47342b041822b362d860aa6750565c80dc90f89ae2104efabda3b4a8233c26133,0x26d4bb134f7ef950425a452e226884d3dfb8810580a7b840500892f26dcbb12a82c477c42b76050d414ad8b6482b6e05a0b402831630a9ae0ad98310840b2f19,0x5a091c5c4a4c73c03d32e61b3a2fac17481b62d05b448da47b44cda12720d4082da3b25512684a4b4b62166ccbb14f70860b12d92805882211ae07dd8441612b,0x1871ffd037c3045886a24188e7cb1297342747aa3810b916f966be9bd6268802171efdc30e34d2d88ecefb44152d856c8cc167535c11603344800f4cd0]) (by decide+kernel)
def stopd8_48:=stops 40 [0x42051bf29d0837c40b997f2841c3ee502107dae2312f65562fa4347f90b1fe4247f2c4625eca2c20fd4c2e65f4a4c70fa940931f528e0e36e5021c6dca3038dd,0x251732ed70c894bb9521e5d9c1732ecad47b9456a5dcaf45dca0428eb042e65dca1808eb1bf1ee50df97728917646228bf744625f9189c2ec111897661220bf9,0x4898ff2223f92b8b997729524bb2]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 282 2475 [0x106fd510082007dc6e08a0171813803e601048062cef3a82550090c0542f511d44350015c0a3d89d413de0193805a37da20a88e61511cc30a2398152e60937c1,0x2ac61118ebb0fa80413150201ef3c609736803ce2c2e8201db5b811a0d7688f618846b954113ed105682d044f80b360c02e3003e641ae5506343bc493e1806ce,0x15510804131cd6a0820884050c734a8028658da8263177d87d4010f91319cc6a0740113810119cd2313ed197fe274e3682731580c6730c282]) (by decide+kernel)
def stopd8_49:=stops 40 [0x8fe30d871fe1ca60bf3021e5f8d4982fcc6e2fc29cc17e609bcbf9191fe45c7f95d8bf9508be9508bf9151fd7147f173585bca0ab2f65522f8d0b996f2821cbe,0xfd30a871fa1ca60bd3021e5e8d4982f4c6e2f429cc17a609bcbd30b071be10a6071be60e0e3ec1181c7d8568e2fc3c4717e1e26071fe6040e3f4b181c7e984c3,0x309871f86130e374c261c7e986c38]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 495 1902 [0x17e19e1369ec09b9c19cc0f6827303c387303d7b10039ecf9d426e3136f9047936d83981e7519c0e08fc784810dcaa21a8810770121c151dc02d30d448441448,0xb873e09379880cc7b10263511cf6821c00eec10e66673c43800e7821bd1d04d1ec9bbc4dd633e0841088267b0a8ce0bc26d3d82043044133d821a827ff0061c0,0x5cc093859348e10f6100c591ac1a86a13758091b062428404e0e0a89088f6081cf81a1a8846e09381817937f9a67c10138ea986919be137d857b423dc2a137,0x1c9cbc4e5627273b7223d9391a23098f4786986d138f9ed910ed05f1cffe00c389c6c4e2e2713138789c1c67c26ff0d4408d417473d346610fe10e801f704096,0x4ea6046f821274f3477939989c7c040ce8e200b982a13a59a0871de10e6664e8e10e67c21bd1c4f93a189cfc4e761be7b1e930f458265309cdc13999ec910e03,0xefe277b1cf19e031c017334274b13a38203f13bb89dcc20407e101c4f7422298233e4ede0c276b084ece0276313af8dccf8867275b13ab9a0b309cdc6c23886e,0x101f8a6b58093c389e0c4]) (by decide+kernel)
def stopd8_50:=stops 40 [0xbf1860bf3070bb0460bb30b8e5f8568fe602b4bf0f11fcc1f897eb8c17a63317a63217a58c17a6160e374214c0e374c1c1c7c823038f93015a38fd0f13038fd,0xd1860bd3070b90460b9279305e9891d2f4c2e397a6246cbd3015a5e878982f4c1f897a61317a61b17a61517a60517ee8c17e62717e61617e68c17e10a60bf316,0x10a60bd3160b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 908 2530 [0x46e0e44b4620843f9987007dce4c802e678ca8410f68e00c59c9904678b09869e460b4151c42dd39d119ee5488437f3e93a9da67c67a0271ca771f4693a504f7,0x614261aae039ec46fe0542bf6504453681526f6505a27052744c4ecea9821587b35827bf38899506094d843f0c6fdb7ca3161b01d64639f041c79164f04c69b4,0xf4805fc6c353c1116018b0600b9816710e0a97efed3de7ca228487816884152649ea0b477a1423d82d44d3410539ed0810d4f6027ff0061c01364cf4133d8608,0xb8400b98308741768f348a018300d78354c111e01f709ffca030e2800b98a801877ff400c58479e02e6028d23367ff0244c2005cc33f4603161125e846be72ff,0xff7663511ec40a0c78c00fb0805fe30c13ff8030e00bf0cf689a7b081d0430417a3d881021d0408210422099ec310624205da1c6559f0422099ec3052109e048,0xbec03ec568f1cb426253e0fc725ed37d04c4d35d9cbc0b2ac89f5e268017e03c727ec28c06988978710e7c224ccc4089a3d8fba0848110214088108212f0e0e,0xca0a74e088433da072629d8c203c15002e619ca7ff0061c37cf6202829ee02af82a15994d854d51095183f2d1da131082a4e0710dff608dc77b32b4286471a85,0xb07e989e11efb2fd1bf9f44d0227b108a622b419be501451d53d044e048d84ece8a6021ed6b11ee0b88930a254e0fcf091efb3d9ffc0187048d8588c5313d8e7,0x2458ac17ff803162dd088b1ce8030e3ffaf60b3a2237f05bd29eca0802e603b3efeb3fed9941114da7b2829d0487867bbc19d7b04d820fe482e33c9522c4e12a,0x63733d3279b661505c148ca7b42c66284c69b44cc245c9111f4653a409202e69da458bc203ee33d088f1fe9ffca030e288a0221226429a3c8c44ba405202e69d,0xbc6f9ee059a0242634da2371]) (by decide+kernel)
def stopd8_51:=stops 40 [0x8511b1c6e88d9c1c7c8211b1c7c88da61c7e07288d97a23621e5e8d488d97a237b8bd0a711b2f446c9bcbdac38beac38bf3028bd7460bd3138bd30b0bd3460bd,0xc5f0438e2fc29d616e6829cb70a7b05b8538c2dc29ce17614e08bb0a7105fc8f8fe14e98be0a75838d70a726f2dd054717a82a38bfa438bea438bf11b5838dd0,0x8438bf5851c5f8d4ee2dc344717a1a238bf0871]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 423 1422 [0x506e0670e9dfeecd9e993fdcdcf6d04766c22853103d8a074504617e7cffe00c38a26c512e33d9f64e26270f05126111eca23c1427904c9c9c14026c1c3639f,0x5fc550a28c2136a81c2a0712017300e78016b154271b205a26820319802e32272f0052e04d004bc0880e1523a90c1287f34283b021ccfed72cca27c7b273f02,0xdff63b0a8d4097b0c42ca60388a2bc80a5c89c4c4dce1da05a0b29909a203814558270f087690854408d4e782074030e01f700306014ac239e514e12ffe03160,0x72515e28ab02d1233f451764228bf14c33f0a88cfc139945d844f8e0580eeb8a2dcd1084cf6751344d101383840702083080e228b31f9c94578a2ac2038d42f4,0x31b9cc1402d644e7e26ef003460a8d423d862b81c451661d880e3533d37fd8ef382a35025ec13420af0814d0596c20380b2f90ec2727024289f2c4106101c47e,0x519619c0e67f66910518e41328c]) (by decide+kernel)
def stopd8_52:=stops 40 [0xea0e27d30a1c6fba4c38df4c7071f60930e3ef80e2bc384717f50717f2463f872882fe4847f0e52c5f872a62fc39530e37d30e10f37c58c717a2c638bf8438be,0xa22638bf2b71fcadc717f24a3fa63838fa049871f45930e3fb8261c7713aa61c77070a61c7f0f4a61c7d103a61c7d544c5f541c5f544c38fe4c7071b60930e36,0x2cb071ee68b0e3dcb1c1c7d960438fb2c2071f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 529 2611 [0xe61da3534421a88102689a6b8a3e15134d7699ba1850a619ba185018c123028510e208ab470073c00b9a4c939e21da4708ab2400e7857b0f728ca8cf96380346,0x43134420382fe8619f214320b9028d44530ad16f430cd91a8bba02351081085fd0a9054880e552f7445b1689a131090b410eef08b30b4d742674c4089a011d92,0x48c608cfc2829382ff60e931a4631389368840fc571378364987181fa46215c4215e029995eedfec1b22046841318801a302de8619b235134d7177430ce9082e,0x91a8518a403466885c38cd714a8848c315316303885468c5382210ae0225b0a82a1142870a8484a501b940bf4bdd20a410c84644530a97fa267e155fec1d263,0xf4aa0bbd4b5d0c9d0c17942a1354d19f1be1a4606315ec358268810664e91c40ae20a0021e11410a88404548541098ac8625a8a65fc8c70cc94ca05fc8c6550c,0x23083a410367a187ad0502b50630c5d0420c418831]) (by decide+kernel)
def stopd8_53:=stops 40 [0x4871762160e37c21440e37c41c1c7d821038fbd438bf0d51c5f1398e27c8bc713e33238bf1951c5fc948ff24e3f84a8e2fc3f4713e176389f0bb1c5f965838d7,0xb2f7b0e2fc61c717c15638bd0ab1c5f89e8e2f834c717e26e38be5c51c4f8d68e2fc98c713f00713e17238bf12d1c5f9f98ff2563ffa1c5d821438eb180871d6,0x21eb2ee4b47f1eb105e961e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 479 2109 [0x427c300813df9a213a852660a84f760c4b988a6085427b7240496120a8810a932040a0c484311ec10d44082227b313818b602899d4b68404f5e684e0e026ff14,0xf5c4f2e270b73c3230078d1c079c525e45b05086085440896da0d54167007dc2048b806bc6ed00d9cd114da267108a018b081226366f684caa35023de0485813,0x53d2528e04128bb2033f2287b13ed87652964182017d8a51c2451d6591a0425286b7293f0849a149db9ca4dc2200bec0604945b99e9e8083c514e0357c143b89,0xb50a2fc1443843b4adb4a6e40e099fa26214a9bd8ec179ec4b62298541002fd4d006361288313f1802230728ef14a58477846399e7e00c98a1fc4fbe07f294f0,0x2fc1c8eb3e11961024f8af61eed05a203891310251dec76951a812f6350a24c023511ec1214152c4916882a3508f6194da22d814a79a229a903a40eda3508f6,0xa57cd04017f0804cf14ab86a0b4f64b48547e52b601eb73ca55c6c31346787b16800ae3d823388]) (by decide+kernel)
def stopd8_54:=stops 40 [0x70e1e05793a87095e3d29851f725e98bbe03d25593a8f495685e3d25d8708f497640e9851f67aa98bb207e05593a9039561c240e5d8f58a2fdd0f597e3d670bb,0xff04c6f675f02a14c75f04c28efe098e1d60b8263af821795e1c228bf741c25f870ce2dc384214b70e1385d870822ec384417eb8384bf9311fc387216e58384b,0x1c0a84ab5c9e057f0385582e055f0105fae58feb923]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 410 2646 [0x8818c6a200d7c8a6d0a15095e4bc0223020a39a00d7c0a098b98201a7801af8137c0a5a89a14758a102a7cc06d862bcda0508f64786088169ae1ac0060c20a08,0x159ccad0158c35101b267b08c312689a268aaa21a89a20514aa27a88310060e0cdfc1149ea072c783381f803c6108e600a1911f10261f4c400286050d440825a,0xf9a0c6819c03073447e4802860a304af34401839a28f8235c30a0ce7e497fc11cca9a0880fc90a095e2ffb440b408da350210351d4118c105085d44bd441416d,0xa0280c88028628c7cda4bcb680f0e61460901945e651a10280c8505a2be609c100b8c00f99aa7303c05a4bcb60b9807809f7201a]) (by decide+kernel)
def stopd8_55:=stops 40 [0xd726387dae0498fb4d9851de98784bf1954c5f4998fe593083f55b47fe138afe0b0af35c0af085e057f01057aee057f0c85796e057f056b2bd72f815fc0decab,0x7ff498bb2711ec9c531760930a3ac1269c7d9a0498fb180931d69891761363d84da62ed308146fa61070fb049841f7d1317ea9317c39a98bf5c9851beb9d2637,0x404c5fa612d2f95bc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 552 2660 [0x76300c9c4f5ef10c29b72693ffb8614d98310d44081e7340535e29ab0208aa144e84319ed37f042a086229a702151014d19a14103ce6d3981e0533e047fca2f3,0xf0c29bf02134401e986a269ae551003060c426880e14df82a2005fc188a614dd86a28f8d4427c40fe35114caa1ad2188765402d391d4475358465bf9ca6cc7b0,0xa288c4fa007cc53a64229d29cf0d429c7020a802feaf8539e3a884fa8f8624035609686a210a72cd0a71d5f278a29b71313bd0bd9e6fb3a5b29c308544d35c51,0x53ce29e32beb0ea01281cb401db053be155f157a1ea01281cdc601af801db053ae2be20c427d203174786089e313e227d0a72c6e08060c08402e314ed914eb8e,0xb8c87829fb015078045f12f169b0ece654160a7dc08be0a81cbfa00f19a30bf2dc01db3401ef054060a7fc53f6129f7229f30826f80d7c53de29eb14e98a6ec,0xf48b51a9e540e03072e78fe814d7cff6723a78540629df01838402dec4bbcf4f8653c030715448a86c3fc7862106c614ff80a85c188161854260a82d3e40b0c4,0x4c0a82c4b865368201119630050c8021f229a29db3502ae870ff940640050cd0089c829823fe5019a8c014320089c810060e29d76b29bf6bf388a5ddd7102955,0x15078310b53813b114c30476730cb608]) (by decide+kernel)
def stopd8_56:=stops 40 [0xcbf113385d821132ed5c47f9351fcb089883f44ec44cbeec98bf8498bf25b4c5f8b7a62fd307a97c983d4bf0cf4c5f8b8a62f82ad317b49317de1317e986bcbe,0xf0a3585b9a0a32dc28ce1760828cbb0a3105e9838feb9a3f960a3107e963072fd734b17e1462da5f161ff27cb0ff97e2ca589f1652c5fac8962bc44c517ee844,0x595083f4b079883f428c517ee828cb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 593 1450 [0xcc2988ae65b40b865b03fe431091cc298542e1a8218858a98544d038eca6bc2b4024395e87768af09e3b29ab0ad005a657a1dc0a84c81020a09a6b8a3e552db4,0xb2a270842424a8908d4408a88c350a87c02089f407eb5cc44213e7b028cb215c10a041680f375cc30a86c57da5b40280a60c0b0a5ac1c29670d448066c084535,0xe22789efdc115447b0a88a88c350447b04d0416829060823dad4169ee6a0854f635044d3d81515855b11a89a0b31a9ce6e2210226695105456688a89c2014bc5,0x3ff2620548ee7a2a430bca8fc902d789feca8ec2152dd3c0a8dcd0a8cd5f57931025622b81c56c7acc2d046a33da7b5efaf4019389ebde86a151797b5a9ce805,0x6f15338a94c5b15a04549e2a371ae9a2b04e600a19054d62a67061525845466042a630221856152fb9e54b60a95c152982a0087830a93cd0a92c0b5e11eb71ae,0x654f62a7315358054f152f95b04d29b412a7b217f80cb8aa1c5506688a9fc47854f62a7b15378572a77205fe032e2a5b2b609a531a8af2a5716c5626854e612a,0x39f0aa9c5546f72627f4b692df6899caa7c5536110822154b82a930551e10aa2c902e7843d8667cd79efce4cf67bc032713cf76886f82f]) (by decide+kernel)
def stopd8_57:=stops 40 [0xfa582ec41ba582ec41fa583ec41fa5844e3f4b08587a9a2c20f5345841fa5841c3e4b02107c96e820fd0ab105e888882f4b0b5883d4b6a107a96d420fd2ca8bd,0xf45d960428eb0412a5d960412a7d820fd2ec44411762225811f617608bb0fb0455960fb04759a2c08f32c48bb2c2051fae8b083f4407e97a58407e9ba58407e9,0x341765f960d32f4e04a976703f4bb111385d85d9c2ecd16387996]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 800 2558 [0xfe313cf79545bd88441692da7bcf68ab2c156382a156182abf2110c2abb342ab702e784a6dc0ad72b74881312b707ef85be5566e72aaf155582821784f05cf7b,0x204f73de21fd60e4c40827bc4552617b0981d2b0f6085bc3fe7bf7c7e6bcf70a90c80fe7213de551ef609ef0ffcbf61855a668559e3667da4b20492a3f025760,0xb855c62adf5bda089f47bc4172595258252c8ab6c064e4255ae40b96f2acf0803270556e2aa320d271b688ab5c15258548ef631f25a0a8552ef616f110a05a,0x57e009b087f78d9579805bc33c045608622abf67c434bdee15116f0420c4805157784f8820549e094f73ab7a40ba2ad3055762aa7738695a3f2de55d6f795739,0xfac41497b5e72efbf3952b8255c7bc3fcd2e81344188ab0d9f178699bdd003860fffbfde283fe157d8abddee0b8ce1855de6855be364f11ee0b8ce54a6095302,0x2d60558ef7038a0a88003ec2ff6130ffa3dcb882a157d81054f60200b7908123dcb88f62220abddeed005bc29741503e550ab8c9a7b4a882a1ff0c49a0a5ef2d,0x80f7c8366c05ce0ac9c56462b1f05f958d8ac5c55b60ac4c9f95878ac2c560e2b03004f610dbc4f957384152f8256ca9815659a29615120b7957f81205c4a96c,0x2019f90838f505636e60568e04ad0c2b2b2f01571804170567e2b3b0a2b37202e70566e685666e74565e68282b2b156f80b9c2b00f7c24f04d654ce0a470958b,0xe56c64081e456be1063196b116f2b470d42b5b00b402e71b68209cd0ac11ccb7815ab8ac7c08ad4c0860ba00c3c22de350ad3c5bce60566613ed015fc15a5856,0x32642817115358319c14ae2a2b0959380ccc21b3e019315bf8adec82b776be61820199915b98064c56de0adac566eb7a17fa00c3c91bc2b230207b9f995b3ad,0x2f78d4415042a5bc1416f10848310ac6a217fa02b8309f097109f2b83157785686a15759a20adadac5cad3c256761021573856]) (by decide+kernel)
def stopd8_58:=stops 40 [0xaac3dc444b2c3dc2ed616e6bc163dcd16147b9a7458f73412a5b9a2c1fa6b9a2c1fa7b9a0bb2dcd160bb35cd160bb3dcd160fb3dcd160d33d4d07e93e682ec9f,0xf85d8a2fe4fc7f0bb09527c4442ec9f1110bb2fe4f47f93b1fe4e47f5cf1fc9647f9371fc3ec254bf2cb9e5f92c962fe707e93e177389f2c3625e84aac2dcb04,0x2543f4bf1111192dc44434cbd2fd1fd5dcb17e2221fa4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 377 2762 [0x77b4450ff96d022a88e8f5e08b608ac1782e571e2b8b5b10430ae0cd0b5f140161920c370a825860ff720a88ea15c382a08a0e8fdc422a850cf7a287fda84134,0x8407ff85020815c7adfbc2a6b420c2b87204d11ef010a80586134b60880517342b4427da09440c7a14ce54c368c215cd8410095cbb3e15c981596c6a265d16b,0x688970b608ae4b820220ae9c351015d18ea0a3dd5441820788aa5b28069e12688ae7ca148070a92f2da15cb856881710d442042688aa229ecea0a47510282de9,0x1544026191ec0ae8c8108a041056822006102212115440841850484109f0a256f]) (by decide+kernel)
def stopd8_59:=stops 40 [0x5f968428ff745851df28a3fca18fe2a258b71517458f72c1ea5f84a8a2fcae4254bfd412a5b8d884a97a5d63f96095147f962b92fc2ac3f4bd9411fc2543f49f,0xad8ff2b23fcab8ff2aa3f9a9532dcd21396f2a23fca78ff29a3fca58fe687dcb79491fe51c7f2a71fca9c517e5da3f9768a2fcbb4b0a3fcb762f4b76147e9684,0x1b38feaba3fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 451 2793 [0xb09b456aba80431054533a2d6ef0a89094cf8c15368299a68823da10eb4421047a5b0502050cc425d2d89a205cfaf3e0825896a2684fa5505a6b84d0ae5c30a8,0x893ba8304b1c8401c6cbeccf92eb444ee853f95328244b147ebcc688fcc966bd11c288a85fe6cf64b087410142883258541797d4cc75829f82a6b8897694d025,0x7a15854565b57e4420164350251cd1086244da8168ef96dd88222630874976847a353442696f404bad1087e2cc6989a208f33fad209608a8c40a42045bc0447b,0xf822110a39b7ce0965a5e201e409f10ae47c427ce76c13ed04e6af481c2a2042a21a820200399024f885723e2b6255102044081402c110208277d0204970ce60,0x204]) (by decide+kernel)
def stopd8_60:=stops 40 [0xf358be5d58994ff5c2f65fae17bac7f843e62fc9cc515f2d23fcb38ff2ca3f9828ff2c63fcb08feba23f9be8feabe3fcaf8ff2ba3f8cc8a2bc666717e68664bf,0xc70bb0558bbad2da5fd696b2feb1fe97f58994bf17b1fc5eeb17f595f4bfac3c25f8e6d62feb08c97f590c4bf111ac5f986d62fd756387dae0558fb5d5841fa4,0xad60bf1958bfa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 555 2800 [0x203966710047e04421b6973ae61e808fc2adcbc40a447572ae6047e04b0481da27cad13e5b28801630d467109f48dfce07a2d893e0b98088e61510542862134,0xd086c481084086142a26824c29b041882fa2a81e237f49f400ad9a09cc0f40820c1044d146b9b9a348b6fb9f98780b5b9fae4c1488eae55cc05ac95104c40704,0x1c442028f6cd6a20e9a6ba0403054a6f51203b410090c015b82e932284125a81c34d114268a609c691a1016886a04018320e21143402fe68207404c370090c09,0xd9a00cd8d70a9a84a29886323820121802b72117519142090a101b0a10a0a474084840a04422a740bc2673c0a3328827a54880b900a08c8e82988a476831a108,0x3061400bf93815b8a0b811d8b2f0060c805fc0a10339a8482dfe10a0486473c05fc808ec6a931d2368c02432017f00adfd004764282608049e008ec18b7f4011,0xb858a6096a3461885c1c509a298aa3689d9b442102d4e45c0c084042780]) (by decide+kernel)
def stopd8_61:=stops 40 [0xa97e1aa70bb041aa5da098fe1aa3c25f8e686a97eb8354e1f6b8106a9f61aa20bd5c1aa20fd5c8265f86a8a997d58517eeab17f5a717f59617e6ab17e10b58bf,0x2dc608c96f2e23fcb78feb84b4bf382325daef45dae0428eb042325dae1808eb5c48bb102325eae1070f95c0841f2bb5083f572a107eae0f3107e86a8a2fdd06,0x1a1192dd706997ab821cbf5c35e5f88cd8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 517 2828 [0x1d902bd14f189a3381d086b88420085ccda08242021c44d740806694dea2682e264070c8fe30402430056e4225d28b411254170f01c45a0a4d114268a60a1010,0xd440b1862a6150a09011d86a2689a6b8a3e150631a8900c1831080e1467512017f01413862d664101f07018c9854e7b3b3cdca3ff11a8a9823d889a26880a551,0x7c6d9e19ff6578d1bb7c1dece6d0833e6e2cf77ad41002fc070988dc636884530a87186242c313446b8a3e18b188766b8094e600a19056892312140b10503771,0x78621e8b918a30415142ef404035314a8ea3406af83fd55d18e90c4e9d3a7049c020f05310c6828d9feda0c4627d1b8798ca27c170de7fc171a8504105a07c04,0x73ad1092a08ac633d8530a94da0251830f74567b1140e350e7430ef5aa2041009ac1847a07fa83a01d05425d43d2e24630064c11814609cc5601878337892b4f,0x4844081c10a882a210087fa0a8]) (by decide+kernel)
def stopd8_62:=stops 40 [0x2105fae3052fe5dc7f5511fd7762f57422fe5d47f1194312dd71fd97cb8fecbf5d2e65f2e2fd2fc444c34b75c80a5f88cac2dd705597aba917cba917eb84f4be,0xe176083ccbb40b1fc3cc41c3ec1079883ee5e4417e2102cbfe81e65f87990497e21b1c3ec1086c7df46c5f8b5b62ff5362fc3cdb17c37220bf169105be2105be,0xb2a20bf0f3145fba0f32fc3cc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 642 1488 [0xa83d8e102209880e1505ea074082416578f6071a857d668841503b404c3082cab7b2cab34016f054457de03b4f7b44594e08c0e350b0dcd0a81104da20385410,0x7f9ec4960884597611ecda3d9cf23b38711023b2f609a730a6047e109f04589e039ec8f4d23a10e01e99165b8b2cc805ac1880ed0b2adecb2bc7b6887b1c071,0xef4049e0c428499af616f4d1025b10e3cfbd009b84088f7d5d22f72c323f0c2cc7342cc31b4022150dd1c972251fe22cbf005be2cbb08041b055f20fb960a121,0xb36c3504168ce597e967b13311eda0805de00abc6c267be712cbb1b1cfcb1104cf6cf2582f3de2b9bcfcb481059ae01eb059a63620599e3d896658aa237f51e,0x27d09a166fa3c304e607954400e58dda21008faaa9370b35c1cf3de598e9643d601af2063cdc4805166d801ab21aae4de1669839e59968f696f2cc310f38d9bc,0x28029b0166b8dc4b3ac0171908177b410b39c204e720410e724b38c188018b08b34c6f0402e3003e61099edaa2134370c42226880b38c1505a27c48e601f603d,0x81b6859e6041109cc0e1801f613e2688b3dc478d4378811081682077786b89f0998c20050c2736859e6682089f0b3bc204e704cbe684cb60a88044d13e6b8737,0x6a0a11369ed0840]) (by decide+kernel)
def stopd8_63:=stops 40 [0x5ea20bf545ee20ff0ef105f877aa107f985420fde8a8bf544125f8b5aa2fd504a97fa9517ea8bfcbf1035670fb04206acfbe83565faa1ab2f89dc415e4ee20bf,0x4e2fd52c2fcd2a2fc215517eaac17e31517ea8e176095176a8bd4bf546fe5faa2f72fd511697e1de3f877aa2fd52c197ea84583fc62a107faa1070fb04a841f6,0x1ad105e9f6882fd50a2fdd2a2fd5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 970 2878 [0x17f288c4fa0143c50f09400bfabe0568902bebe5b109f0058c0a006ad1e4b435122b429b424c77a17b3cdcf65bf8ca29c5a7b260cf69bf8814e0171801f31d4,0xb1af19e13cfaf623785b4d059c7d8cc415108a79489945de2102f7889e21216cfaf6188f68dd2970a20a871820544627cf19400c1a3c402e31505418c6a1c608,0x6351ec177b39b409d4cf9b87b10a1512285ecf6811c64509acf80820505a20072c0cc423d83bc109b6820859e7b660544873805ae00a6c229e51427ce085100f,0x1cb063bf230c971bda21dfc4236c213177880401cb083340211d642fd7af6b3e1f11113105e73d4bf3e5686c267b03e2147ce1310923036811f62290a439f13,0x5e1ba00b5d1d014d902568c4150d8d448634211ee28c451d79ef3e07c29e423cc1ba671007dc122e2a991864d909de6e8ad0a79023bc08b39b400c58244c218c,0x173e47b1ccf880fa18c8f2e6bc562903e22a5d02510d42b4eda44ef40949750512a14d108a9ec49404c179cf4b3e33284d579b1244e21191c5589159946c0a23,0xc58400e583a8922398f9c02d7084ffeafc80c58005fc192e8e59cb44ef400e5840d46825e082130c77b31085a499f371088072c1cf71a09783bd0bd9e801cf,0x89da20660bbc45ac878cd9d220241c03ee100396413f9c401872c5203ee00183064d8dc018b140a6c8a21bdde00e58a8029b204b3911df2d2cc9042816b80903,0x484b892d29428f8c04d70cfa00b5d2e80a6c80c492881042a3bcb89114489889341422780e7d5b2a8813dd45b04260b4406e204408ccea355bcf8b1a09943636,0x7bec2a081591ec37424c057bc45ec05a8e778c2de41334f88433f466bb4142f67807d8a205a130669342de412b6ef682130e8c40cc0de02825e28d789b8cd028,0xf616d08b79b37f39313de205e9712de08]) (by decide+kernel)
def stopd8_64:=stops 40 [0x20bd2eb105fea145fbad45fea25d2ff54e2df504296fa8e177a811766163f8897b2fc974417fa841c3ef502107d888ea107e985882ff5742ff510497fa8bfcb7,0xf6301083ac4122ec1742ad74c7f2331fc1741075ae9882fc411997eba220bf16f105e9be882fc420797e20e04a9f608404a9f7d0254bf16b0952dcae4417e362,0x3d082ec1081475821138fb340841]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 920 2922 [0x925bd3bd1b48a9d013de07c314b2a822099ed12c11f4dda201113428ef2de2b8541133e222eae18f92da2041f0047c31f109de152de2bda46f13de206649fd88,0x67732218c015d6f175f20a077e09651020883fd0624d02310145c0b862175b0efeef091f096f426622108104ba94211ef0c968450104d72ea414b4568808da12,0xd9c53108b7820825862116f046a20421de21f176314c109a14620e32d829a22464a16f01401619237a69ef103722a96f455ce8e69c989b782ff03bf005ce05c9,0x8c7c8f16885219af616f6a122d8207642547eff62454a91e3bf829d82a242211335eca620413f61bda23d86e73c9784c50cc5a2f60282de0b418d344233f2c5,0x23d8890cecf1008fc7b04e600e581de6e2217b01cb0081f00a5c0afa3505a7bc01f31b04f6082d116f0a91e8120c420404616f27a44de0231c7a4f89b03794aa,0x8f13e2063afdc6901f38113ea7a32e8ffaef83dafdbc4551002d60960aaec0e8227c4227bd05679b8827b044d13e138f0a8845bda7b1a88274c44b5c1d3e1ec4,0xe007cc9d3db829a2b109978e7c49177b2280326e620962005ac84de845cc3c401ab2568ad0aae596b980b5830c390193054b7825525899ca07ce40326024ac6c,0x33f02a5fbc5e1c224607fe1033f04e3b9d3fbd007fe1093ad7a834ec6ca81282534f44cc9422084df90d1d46205d484ba57a8d3d145d1069b802471ce50a041,0x32610584897ea40726054740b7b13baef0d3f085bc03931548f13ed102e067ad1144fb4378061eb794101a328258a463bce7040b85dc829de8d94403ff009ef,0xa607134e5028109cf200bfc29c031b1402e30805fe40d3127e88350d6e087696f1343464524565db90378bcb858c0e4c8272c]) (by decide+kernel)
def stopd8_65:=stops 40 [0x3d4bf0cf105f8b8882fe9082fa9082fc4f4417de0417e10e20bf34aea5f881af2fc415597f00417e17220bd1025a5fa9a8fe3063f8c1882fc41c9c7d9a1070fb,0xb0410e5d9a0410e7dc00455921455929c5d9a245d8c2455891922ec90959762c248bb2419a5d921792ec2049176484ccbb0dd245d8b3882fe1082fc544417e20,0x6810699f6084dcbb34084dcf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 1174 2747 [0x5c7e17b40a02e1f5bfde200d3c229735e83f6fafe79c2d9767d171d83e2f5ef78823a5c2e1b08069e35ea5d812085eac208609d72048003ec83f5510622886a2,0x4150b88c9510b388bd980e04ef9344001f641f135fda3df6f9735e7bf39313de209e9712de185b36f63512b7a012620b65c23d9bb4b7a0523782096140827bc4,0x52e3db42da308352c6e20842de081111ef681c12e27086a0bdb843bbc279c2d35d099864b2d84cf62a5a02d9f1b82022d2d86205532a855a86ebde8f60882a2,0x9a2420299ab6182133db44867b7a35c0a5c2d46fb78bddbde8b92c1c0a5c5c8e17a051ef4083889721b3e8352c1f0c40bdd804415c8029704f5805a7bc01f308,0x83c807cd6f2a88016b34100c5c7bcb93c200b58f64b0396d38b3dc6e2109f08f1b78d4d72aff0d441897304add34047e47b37480d9c171592a478d3053b04f9,0xc2e77204fc4b9cc8b80c173782c83097358043b24173397f2b07085c0e2e532dfd1229043b73a007cc8369c041e02e6305cbe4021d80b96cbf972b8065c17298,0x204ba7c0974d812b03240706e702dfc25d2e2e93200e0c5d1e2e8b085ca6020f007f62e8716438ba0d6e5bee00e0c056162e7f37fce01078b94cbf83738b9ed1,0xb3c8bb2c176382ec30975f9bf010fc5d762eb71753842e0b163582eb313c2b07213774486500276581c88975781175582ea717e05d166fcb95c032e402762ea3,0x79c5df68e5dee408b1bc084617c25de6b72eef097e17538015dce5d1e2e5b2fe010d8bbac5dce2ee35b976f903258bb6c5f975380ac2c5dae10080e2ed320b,0x958790208c31810b83178d8bbec5e462f1f081a58bbbc5d566fd7f3be00ed8bc6d6e0c962f1701a5917e17898bb7c5e1e2f0b17839bf685bee2f032fe205dfe,0x8629e0979f9179d9059065cf15b81f984fc5003de076f520948484aa085e6e01db179b8bccc5e462f1f24350d42e9305cbe01975b9797908bcac09793922c730,0xece2f635b979982efb344df974b8b98cbf803de2f330072e02ee717af99d2020f05eb62c8717ab8bd4c5e9e5fc40bd2c00f18bbed1cbccc03ce0bd1c8bd0c05d,0x45b17bb8bdcdcfd9d47e403a3344203b60a8208bd9c5ec62f37178d803a30177982eaf245e6e01ef000cbadc076c5ede0039717b584d11589842430ce042e1c5,0x4dafa23d20c3582f8717b58bcfc5e4e2eb717e5d362e732e65f1614802a70a2f87201e3178d84be0c5efe03a3017658bdec9f8db963b901d184054e4fc2e0320,0x60becc176f917d78beac5f4e2fa317d1842f9f13c2b1f017098412b1719fc817cd84111d91186f097cb8bb9c5d862f930217958bf2ebb174f93f0be3c17078b2,0x2ecf22ea3173b9342fe317e01958bf7c5fb62fd717e98bf3dccbf2c5f462fc139c4243534485082dd3f425f8e2fc317e5f4602b2317df80beec2d5642fb705d9,0x2845fd62fe739ee9e88c4a33231b65617c780dcc06d782efc09662fcb17d382e17164d9a15939df75750a94727029188701b560b8b05f162f6f17a38bcbc5dee,0xc0b0e0300305418f7205b4190f05ffe02ffb0b4002b865a04d70463bc17cd80f6dce0b3bed248803db2406d98bfdc8165fe60431e6100c89848104bfbc05c464,0x2de601e04565610159b8118059a0881620c01]) (by decide+kernel)
def stopd8_66:=stops 40 [0xeb050851d60861c51d60a70a3ac33c115619e0a71d60a704a9f6086c4bb042e25d829c30a7d821e72ec14e08d3efc022acd7804759a0428eb340a71e60834cbb,0xf97f1fc6c4e1762e270bb1e7385d9a3938f30d3385d89b9c2ec21ce177ea71766bd177e9634bb97df45dfa40d2cc777d1663bbe8bb35ff45d8b382147582ec28,0x9871fc4b4fccbf9851fc4b4facbf9831fe6047]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_66:stopL8 stopd8_66:=stopg8 (stoph 570 876 [0x4acfc60062ff30c8d8beac2301709f2b3b18058bfec322e2fa722faebbd597d190f32b370c878c05cd05096f04d725a2f9f493359cfcef396f1124c88c04c22a,0xf76688c0ac0b0302700c8781a8108a5cc1811840b0301f1cc2a20301b02c4150440b84856126828b89c85080a84c134b90323e5617d7b985f5d7de55980787de,0xd44eb3795b584f8cd98768c2b112e2b21422a1704d365617e3b985f5d7624bf0c89e85660661d893027180d8460662de566e48440b85b8e120b797df80c0bc05,0x82b8c14d2c4401b8e66609e304b41b20b3037181bb9824b13999048a1fd98608e19c7086086303f734181dbc744f824b1efb0cdb82fd7344606e3037732fcb08,0xb913411f030ce199cbf7dccc19c06e3bc763cc18ceff3dc2e55bc4ff304d720d92b6f2146bcb1eff0cdf866ec17edb9906cfaeb3c8241fd2b0c17c3dee305b1,0xcd401c26a308c1ec2c7e4c1bc3ba1183b83299984a00e60e602e2f154c7e4c1bc80addc3dee19c717f1906e5baf5d79567346332213e2306b4b2b77089a15b9b,0xb60b760a0c415134131f9398624ee204d2de843b35c04e663f29a0882f82d065312a6d123a860f60c20c2c7e520c0e08b8dcd401c26a70831f97754cc1fc8b8c,0xb613692e3505a2cd0a2fc1845843b4ad8081e8e635102c10486e23cb809ae5b4aff6350c21cd10b4111df]) (by decide+kernel)
def stopd8_67:=stops 40 [0x8439ee6a716e686b4b799b1fc6bc234bf5411fcd21596f3323fccb8ff32a3fcc98ff3223fcc78fe3f23fc01f92fe01a597e33e3fc019f2fe6347f98b1fe6247f,0x2fc4dc517ee84dcbff026e5f89bee2f8d06897a69684af087145fba0872fc21d52cbf4191ffc04397e4d610e5f0e08ee68704b73410a1a67b9a0851373dcd042,0x1d06997e6f23ff80d3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_67:stopL8 stopd8_67:=stopg8 (stoph 553 3107 [0xfb20fabe8621a5702762298d418fda835d21a4f0882da5c5a3be576911fd95a2ae85442ce34a611a4b005f83882c31391007cad134e65b4d0984b86096c44bb4,0xde0b44268934e6151344085f4531229b44d10907b29815a536827b2d85bc40502d1027b9ef1105f07034f09a0827bc4517b055d0a8859c4696c0702fbc9a2000,0x2281c6051b4450c42688154c3114310212112b12fb96c502b770a05864211026bcb6d10bb883184373c0586010444bb441bc337794021319e95fec408565b4d2,0x5b4b71fa3dc6a0fe5902d1ae80abdd9f44130413da1a742a6b8353e0420435ce40d4d82890204228456d5a10673b86e982fdc1404ff2708c04ff0c651a0e1c6,0xb7bb6c82d1082a4c9774d76884d12fe854a6189a0b0c4235c51f0c63d10206a8c8313454caa0c6842067d1346621c420be21046d0658902c6a22a9ae0ccdfc42,0x1821d0a35c12a89debddde]) (by decide+kernel)
def stopd8_68:=stops 40 [0xf57547fa5b8bea44aa5d524212f905e917d4b717f48954bb4171fc4f5074ae13d99f2e90746f99d1fcdb47f342ce5b9aec5f9a845f9a1b12dcd0f396e1a628bf,0xce2dc33c254bf3ef1fd61c7f0cf1852fc5c4614be2a39c5786784697e3ce11a5f0d8ac2dc79d616e38338b71110ab2f42ae68cbd0ab4212f66842acbd0ab5d52,0xbae3f9c18febaf38bf9c7065f8a8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_68:stopL8 stopd8_68:=stopg8 (stoph 499 766 [0x1cc2799fd30447bd7011065bc47388570c2b972692c134cf9b16730c2b9300d77846bad67c87a782c42bcb406c1344180b90ba9781c4bae0a0afe534412d16f0,0x74ca0381455830d3087690b41e470d8180e77c4d24a91dc042784e9ed39abc0ff64b3204d2256930cf21581348afe5fc91dd0a0e6202089a230cb21730e81afb,0xa39112e18213115dc8856086c1c071145794b328c36c61ae1da02e4b0070791c86c0c8afe64a94ee204352c856189697046bb9e88ee4952af2e47341b0720411,0x88c06c1880917c080916c61d645b299d454c4aa5b2cab1eda230e701da2bc2654726ba1dd957a77689a7b42b0c4f4b82bc30e30a8ea9e8acc37c9dc477641012,0x3dded730f4032f5e206a15cc3c505f30f30b473488fecc3bcf514544204460660c40908302f0841dc268810181584d0413da0c09cd4020858a9860da1830eb26,0x16f04e7145512140a05a6bd7ba0c]) (by decide+kernel)
def stopd8_69:=stops 40 [0xf8c3c22fe6bc7f9ad1fe6ac7f16f5d92fc77c7f16f1df2fc5bc515ee9764bf743be5fcd48fe4ce3f93387a97e1ea28af744ce5fcd38feea694bfed38bf8538bf,0x25fe81df40ffa2116fa2117f08804bf0e91fc3a6117f0872c51efa0516fa0517fa210a3dc3a4517e1d30851fe2cf08bfed08bf41b1fd06c517eb1228bfec30e5,0x10872cb7846e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_69:stopL8 stopd8_69:=stopg8 (stoph 877 3134 [0x1107b0769ec08fc096d900c7a60ebfbd35cd0ef0c03330e1186b9410a68aa00a98382674c2a21a88414c4219cdaba37053702088ea7b94c570143ee11ed0340b,0xe387019b2d71084b8c2069fb1a8118bf30e0a7ed76884194da14aa0af714d108129a4330cfc29a023001730239e0822b94c015303ec08fc204804f704b7c035e,0x2e601e211ec4fb42c7833ea23c101e847304408cc3106269cd0b89a212688023b0535cc0630023b53482a0f8381ce3212e7083f91cf019b00476484ae5a6269c,0x16b2efda740059c93820c8fefc3114d344215e5a036151730f281f9547016b06058b79659cd000b591ee3cea21874aa21210633e8609ae08d44d3db368906478,0x92008c65764533afca62109a2b82206c164b19f440cd05f10220118c5188163523c2bf0598b4e89ae202ce0aadcd3fbf8f19880b38054c2d1988b9cd8848f620,0x4e6cbce00d784f647016b77ecba0a988138d22fa1348f0c1105950b2ea35e84bed0118c59631e8be33812b840463060799a1d17344b185f06bf0582d197465ab,0x16b0059c6f9c2600b38115c0073002a603802d6f643d27b825de01af088438db4f602d60059c2408ab04d3399bd43534bca1f0f0e7b84bac2106691d00b38114,0xe3cbe9a0b4012b84031c768de3046357e0b39a0a91d982c920231965919da87c4c471cfb0e7984bcc211610af2c5880db44e200b58f681659600b3ae38e0a40a,0x7c239440b13a0ad157e183293c8447217c4bec212647505a0a82ca28a0917c8ecc493485f6808c62cb690ecd3526e9a0bafc73ec39e612f7084780463060b855,0x59bc4080a425fe10972e7168484094c1e38f71e46282f8b05088b14ae84101b011081]) (by decide+kernel)
def stopd8_70:=stops 11 [0x4d98ff3623f9288ffd8944bfec7025f8a78ffd853cbf251145f9c08a2fc53c517e2cfd8bf]
set_option maxHeartbeats 0 in
theorem stopl8_70:stopL8 stopd8_70:=stopg8 (stoph 253 3161 [0x11330fdde5bc570412c116f083d003ec85081532a85ba0927c033b042e8b6482669f05088072c02539b447384601f62dd31d1084f8334d108570a82085057b1b,0x1662d929d4969814884c0c213e0307c039e100396484ae5e7134e6078e039e4731f9f0bda6a8803ec213669eddece6c03ec73c4fe7fdc0e820e7f869dbc40b82,0x1a20a8832de0b4406847b04047cd33e9053156f25a36d134f61ce07807d97310073d9f109f686f9f140900e58]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0++stopd8_1)++(stopd8_2++stopd8_3))++((stopd8_4++stopd8_5)++(stopd8_6++stopd8_7)))++(((stopd8_8++stopd8_9)++(stopd8_10++stopd8_11))++((stopd8_12++stopd8_13)++(stopd8_14++(stopd8_15++stopd8_16)))))++((((stopd8_17++stopd8_18)++(stopd8_19++stopd8_20))++((stopd8_21++stopd8_22)++(stopd8_23++(stopd8_24++stopd8_25))))++(((stopd8_26++stopd8_27)++(stopd8_28++stopd8_29))++((stopd8_30++stopd8_31)++(stopd8_32++(stopd8_33++stopd8_34))))))++(((((stopd8_35++stopd8_36)++(stopd8_37++stopd8_38))++((stopd8_39++stopd8_40)++(stopd8_41++(stopd8_42++stopd8_43))))++(((stopd8_44++stopd8_45)++(stopd8_46++stopd8_47))++((stopd8_48++stopd8_49)++(stopd8_50++(stopd8_51++stopd8_52)))))++((((stopd8_53++stopd8_54)++(stopd8_55++stopd8_56))++((stopd8_57++stopd8_58)++(stopd8_59++(stopd8_60++stopd8_61))))++(((stopd8_62++stopd8_63)++(stopd8_64++stopd8_65))++((stopd8_66++stopd8_67)++(stopd8_68++(stopd8_69++stopd8_70)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA (LA stopl8_0 stopl8_1) (LA stopl8_2 stopl8_3)) (LA (LA stopl8_4 stopl8_5) (LA stopl8_6 stopl8_7))) (LA (LA (LA stopl8_8 stopl8_9) (LA stopl8_10 stopl8_11)) (LA (LA stopl8_12 stopl8_13) (LA stopl8_14 (LA stopl8_15 stopl8_16))))) (LA (LA (LA (LA stopl8_17 stopl8_18) (LA stopl8_19 stopl8_20)) (LA (LA stopl8_21 stopl8_22) (LA stopl8_23 (LA stopl8_24 stopl8_25)))) (LA (LA (LA stopl8_26 stopl8_27) (LA stopl8_28 stopl8_29)) (LA (LA stopl8_30 stopl8_31) (LA stopl8_32 (LA stopl8_33 stopl8_34)))))) (LA (LA (LA (LA (LA stopl8_35 stopl8_36) (LA stopl8_37 stopl8_38)) (LA (LA stopl8_39 stopl8_40) (LA stopl8_41 (LA stopl8_42 stopl8_43)))) (LA (LA (LA stopl8_44 stopl8_45) (LA stopl8_46 stopl8_47)) (LA (LA stopl8_48 stopl8_49) (LA stopl8_50 (LA stopl8_51 stopl8_52))))) (LA (LA (LA (LA stopl8_53 stopl8_54) (LA stopl8_55 stopl8_56)) (LA (LA stopl8_57 stopl8_58) (LA stopl8_59 (LA stopl8_60 stopl8_61)))) (LA (LA (LA stopl8_62 stopl8_63) (LA stopl8_64 stopl8_65)) (LA (LA stopl8_66 stopl8_67) (LA stopl8_68 (LA stopl8_69 stopl8_70)))))))
def stop_x_8:=toC256 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:2811=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 466 466 2811 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=2811) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0xf23fcc1fd04c2fe6d47f18d1fd00c697e1123fa00892fc4ec7f4070a5fa01472ed009a97680417a80717e80017e82217e81217e802a4bf4078bb4050bb40f8bd,0x2f91fdf17c97e2da3fbe16d2fc4147f7d36e5fa0145fba405fa09c5fa0585f9a405f842a02fd0582fc6202fd01c2ec1202ec6ac7f0a51fd005297e4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1422 469 [0xa08b448235e511dc3a24a182327214282bd3d385f9cca3b949a28a4ca85228b28a1415e9e9c63640f28ee5268a25129f489dca285057418568536255e938ffc4,0x9fe312a1057a7815a175abca5b05a71d8bac8c2c962323d269c3fb8d2713aba16b57af53eedf2a0ea712a057f7e4bca7303ca9c53e454a44fb44e23b8a8c89c2,0x84a9eaee9363d1bf57897dd17fe55be53a66e5759291ea77fd13a726efbeca1415e9e18568543e55e0535c9794d78bb48c8c94af49a70fcbf4a2b82bd0999fca,0xef718608f44a0e850a0af4f4e2bd27328ee73a2159894cdc8a28505714e3c7207944a159494c8c95e8854e9d389430ad0ad044a9fa34e0953a70a21510e9de8b,0xa142a2aba68ac10982857e696a94d158fb4824e8990e96e8abbcfa150456144a9d38ac2f34050a34f26f5cb44587a43f2a592ee731ca910f11074404d7944098,0x4e051dc78e447a244340a25eac753c523cc3d3e3d121502bfbf25e510f049cc0f4e369236f227d97428505710c2b42add22fe8a89da3d1027afbcbaaff3d7ea4,0x79a46fdeecfe255ee0af4f0c2b42b41168c7ea48f4ef54f45bd776467d78e49a4e1f91efba713ab82bddd96f95ef5f748b9288ce0a74e09479a798ee2219de59,0x3d288df15a042a01777399044887a7132f450513a7b6581e4a18568568f3cbdb24d0580e7982745d13a75687825e6953fdee96c7f67c77ef48090859782448c9,0xe505348726268840dfa51589a7303d6de941fc8396f957b82bd3c40ad0bad5e7fa2ef24bdaf4d7917b28c92fa1edf6e7498503f1574a8576a15e4053ae7f3bdf,0x321d2dd0ff54f61c9083da5d15a4e68e88b89441491d28af9496f30bc8556c15e9e18568552255e4fe1798ac4521591dc5a30129d397fadf1202164404bcb427,0x22b684ce6189da3c68d7a5e9124880a1369cc0f57efe8806e323d2dd39d12f57f6239123f6c745670e9812822a4969a78604c31288864a9df694513a282158ee,0x904c9034abcad10ac1382050b4f294791851e84ca09fa6b92f0bbd1dc7ee4a0f1ea0a2bb410a775e26edba781426d1dc62a55fc3a08174dd169cc0f38f42a50d,0x5cf7f657903faf57ce9a5224e489385d4818532aca326759a132ec85a7fb94653a096c56338ee3f33eba0504ad06d750541ceebaceade8863e8ee33d2bc74678,0x7895ca84d15e3ed229d382099479deea4f33ca745fcf7e11c7525efd74690d3d5ca3ae38910857918c84b32269ae5b18e279a0a8a24f5c41afd12cf71f4574f1,0xf40849d9125f793bf99655f46dd11ff67f6449162e866ef0e9afa78ae7f3b32c8879053df91326fccdf3cf2a642da644931a43466659136251bf337cc89351aa,0x8ac10982857e697f99ca4a489250169ed131a84f292148ac2f3ca9c5673414281404a2f2733ca0c2b42a4210cfcb445641402d3da026182569324951843a63b4,0x739a259d214a6a96a0979501e0a715949827989f0a6b415049931cb54f6513e142b4418568561e513d48271393ca142a2aba6]) (by decide+kernel)
def stopd9_1:=stops 40 [0xbf34f8bf0857c5fbeb05f8c7c5fbe385d827c5d967c5ebe1c5f807c5fc47c5fbe485f854be2fdf1e2eca3e2ecaa47f1531fdf0a997e83e3fb61fdf362fe6e47f,0xb8a17653317653217658a17651317650717728a17600a176502bcbb8850bb282165d94485d84285d854942ec24c7b7c28bf74f8bf7d38bf7cb0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 1455 730 [0x4b650f254e16429458c667f45e4985a067982743d13a75688ea62a927f2fb6fa70e7a0a882a15994d8dd442e49814e785178543bf213cad1bfec59c538acbcc4,0xe975eac4d39dab21e1db2df2fb9fd3873d0544150acca6c6ea13029cf05e2200909e5693ffb11be0a04288ad73103d38828289ed968c928615a15a28e24b3f89,0x509ccf28a1419fce50b2bc931cdc693a583207c5e8ee4c95e5179f6caa4b8615a15ce927cfe1798ac4529891dca2271be901443394a616d790a1c989a0eb883b,0x29d27f1286e9c9b249824237512f53d6827303c9954c82291ea9ea0263509e2a9d1596249d4115fe9af55d404c9ed2c4929790a1419fce5f8d4742fce727a3b8,0x35e5f520726159f3f23408bc413c8aa63aae966327f6bd1be0209033f9c10c4e022568ea326159f3e2349c4e22f104f22198f0ba9ca74b60b89d9fd68ecef8df,0xd872193be7a2b53d4abb35ec850a150a15088615a15ec9491cc68a04ca57a67b8bca0eb473df7ce8102404c562ffc19a3769ce1856858e4f2dc60dfa6b92fb5d,0xa05099ce5c403ce9547d184fa858a455757f5cf5f7545ed8ed93269efee8ac58a6ba9458725a2e5144e8a0284d18547f1a2cf52aecd7b297aabad3ae7a40ed3e,0x704e05684c56050bce518ee323d0f1d0994527a20456414a0a33da4b968494d796c40a1315cb8205e3f5088091a84f15b42673138347ce5392535f17a20457fb,0xba4e0329a6b96d5b922e628a3ec49ebf3d73f7ee7ae91322b0503cc43fbae7380485e7f728c9f412d8ac10282568240ca0a8b74d79fd42b22250cf128e929a99,0xa73277917b9c2e4b9256348425e71342793b4ac2a42b44dfa144ad41328f3f63308edf92b3591a43cecf28bf5dbb22104f250935a46fa86a141974e76bd73d66,0x61f57a99a6412b8646a60b2abe977e6b193191ef3a041cedc933bc919cae743d16895c92e3a09e7607457b9c2e62750b5d5beb3b924e64048820a51233cfd789,0xa2b579cd243c0a79284c772d79450fca9d396ac850f414281404a8b324a093443a2b6e4774542298504e1329634864523bcc1209d09d2682513a7b06428a7c5a,0x4e8772a2fd90f141e31f11bce44a84dfc2a39d271dca13282b3a731dc3eed9282420113e8525d3250b2d48a285049f9c14e9e9e8982d21c91076dc91dc2850a8,0xb0ca03c2a1de990e949d5ee69265128a9d3a74e1538513fc643a504b753753f5c7475d0bba442e2521e9d3a6e953a777294f254e4f1894edba60f38bcc7c6a27,0xc4e98fba4c99b49a3c850f32791dca174691411c495389344e9ba9fa223ef7a0973b9f4991c931119c81e107a5a6eeb1e92857c874e9c9e73283a87b9c499c49,0x814e4e4a130f12829a2274d7750835dc884fc7c99b4a70a4ddcada4289c2851288e1a40f02855710a3b8931a1ef387b484ca15d394c993b91c8ee8a1415e9ef1,0x13108e3640f2815e8ee8232e8729c34e44e9c18f4447ecf4a64fbf72e9cd243f3e98f8267b2208446fecbbce089cd3]) (by decide+kernel)
def stopd9_2:=stops 40 [0xdae3c5de63c5d963c5da63c5d9e1c5dca3c5d803c5d8579e2ee21e2ecf242ec21e2edc0f6505176e8a17652717651617668a17610a50bb2960bb1850bb2820bb,0x11216e11217e15220bf5c1525f854a62fc2a4717f282a4bf001525f840a92dce1c7f27b1fc89c7f483f9e145dba3c5d9e9c5d9a3c5d9eb05d883c5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 1345 990 [0x9d4c62826545352bbd8c87a2224a137742c8a5732a74e9d16e349d4b7b0ba651377baba4c81982e4222743934d910b93c87a737d2a7772a47a44a72678c97399,0xe6411141874132310a4dd67d02064265099d039bff2e919212d3a9c8ee8a68d2ae3140950e7b4d4becce942691da4dc529dd546d414c99d122a44e6d53b490f4,0x1433a9c8ee2854fc390f35f998c1cf4a05684c8c9351945404fa84eba43e8729f6a7512922f06f895ae4f812b67913a70a4c2de52ee211dd481e211e95250a3e,0xe32889925a699e7313ce2d26712733b891dca09c261eb6e96a0f1a4a8b75082b4173d87d557a509a2124919a6774c45346c87f30a32633c392bd126957a5323e,0xc5ff3055e4a131dd143f2a74e721217989da15a10e84cc937738e945138227012a4e08250d764a254e9c4eefbdcf293ccf2989a75591467ad14d05ef63f559ee,0xfa994ebfa7873d9cb386274e87729369cfcf3e62ce23d4cf32a125e511ce249c4509942fd2f40f3bc9e6747250a29f9d213a7a784c0f75dce3642850a8a2801c,0x28a8489d3935e5c96e97ef7f277f217e8e6150eecf3192b24e2f7cb93d79450a9c2a49c2a11723d8ca093e9ee9feaee8ec985f667995dca83a54e9ddaa5254e4,0x921328a4cf5d24febb9e14a285057a7a46cba7ad21799e848ee526f5a15924fd39402d37f944249ce74ef4e6e41774125f7c593e0926239b939832e94dfeba69,0xb273285c63ba08cbdec8b4489c487a7332103a2276fbe649e34f3f8259c13bb91042225e8bbce249c0a17e50981fcca270a155ca20bf3989428ee23465fbce32,0x13174cfd773db949234225e30e8e3eb3c0f6a85ff32854e1446632fd13bd59d3e8987d97d2634b4885f9e7994874a9fde91f8529c9b0925bdd3d99f5e4988473,0x734e4ecd3cc0f42146278c6a133e85f8ceb5f4f525dc508026c5ff31146073a502b42773a2ee8409cc4232bb888a06ba1312314bcbf1dce742c7426512fe85fa,0x80ab8567f9233ab8c02fc3cc5a6b1283a2a7a017e6fdff2559ee6e8ae1350ceb13c3a0785f8ee504e13e6bf996a02fcaa234d0a804e752f533e9426aa770f52d,0x2b412bd48770514223042882047a1328542756915dd35940a6850a155ca2b105104e92f977001570ebc810580500ab8424e93ab09bbfe524f2850a8aaeac49bb,0x1850c171f8f3826bc1210a89284589dd837131d393d79c6351dc62c264fa5ba5fa1bedb88caec4215c682a7709ab046a0a1140a042ebc4b6d24f64563b84c650,0x3de5329b9371243e6fa7b4fef0430a132988a067a2b0082c00ab8114c304f7476515a3ad9143b850c4530a8c8f4266ba77a09501058538ec0f76a337f8ee7532,0xa254185045da64a4c0a140a8ad1dc456274e2b2b4402ee0137914415045633dbc35e041616a37dbc1f7a9d24f020b59724ed96e9ef1083bec015721796f]) (by decide+kernel)
def stopd9_3:=stops 40 [0x8d0bf0938bf08b0b73410b73410bf0960b70830b70870bb0808bb0817e5d840a12ec2082fd7042fc2662fc7447f2c10bf0898be0838bf0800be0800bf0910bf,0xe71fc39d217e10517ee8217e30a3fa217d10fe11113e11117e4d63f9017c80fe10813e10817f3763f8414b2bda0ded07f08d0af]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 2047 1211 [0xb84d4c1f898984d3c269613471356268604cfc26765705780d984cdc2266604cbc2265613270ac42646131f0ce731340f0095c263613170989856504ee201178,0x4dfd6c1fc4dec26ee10137309b78136b2b89b3a9e26c600732de88609af8044d6c036602230200f1801b30879528133702c4c6c25fe68da1432ec552406cc09a,0xd7027a668279e01b307952813cb09e3813c308213bf00366126277616276e13b309d784eacac4e9c2746139f09cd81d80d984e5c27261138f089c584e1c27060,0x842bc013b0285e142b0a1384cdc228460507c283614170a098503c281614070a018989ff84fec27ee13f309f784fac27ce13e3089ef9097f9675a30c13db3413,0xe428d614670028e0518c20517c28b60515c00398514c289e15f50a258511cce04a60401e714d066d2099b810a219a213172143f0a1d89a04bec286e574ad0a19,0x5704c7fe20177009ecbfc527c29361ff8277e11497029260fc523c291640a438148300a3f810a3d801cc95743051dc0851cdb4ca698eca1427345629a07e028d,0xc29b614d709f099cc1004ec0a69b9e299e0532c0a6382a4b860a619a0a5fb80900a30a4d852ec296e0410055c2b3981e218ae296614af0a558529c2b14a33401,0xb008a83b5e4c055c2108013b0541503008a7f8d81438100a7c5341934829f614fb0a7b853cc278e045029de053ac229ce14e30ac429be19ce62681e012b84f0,0xa1854fc296e27ed2b42a76054dc22a6605e20028c009d8d8a7d8414db1cf152f0b82976054ac2a4e0548c8547c2a360081c0a8ba5e4d0867800e615130a87815,0x98156f5b0056c2ad6156720558c0aaf80556c022aae179301570541553008aa78d81358100a4c00f9906872853ec3ffa764527c27963de8552c2a8ee78a6b90a,0x56dc808bc9dc142b660fc56bc2b5615a70ad18567c0acd8050c0acb83d02b260563c02b16011587003989813790ac184045e409e7877140abfb9e2af615770ab,0xf098180457ac2bce42a9e14ff0a5f827c913e214730a23813d709ad84c0cac15e30117815df02bb615d70ae98573c2b960571c5f82b86e60adf856ecd04f4c08,0xa6150308530c13dc89f14770a25909ed84d7cac4c1c2008bc2c66162f0b159dd0b13816230b0f8586c2c2e16130b0790b058581c2c0615ff0afd857dc2be615e,0xb398166f02bde42b0e0555c2a0e10a3d8513c09ef84d8cac4c7c859aceea9ccb80b338598c2cbe165b0b2b8594c0b278592c2c8e16430b1f858ec2c6e130702a,0x4f9c2b402d3e169b02d2e1693205a3cd157e22b76158b02ab6150b200a30851fc28a604f8c26ce4504aa5200ae42d1608c77561180b4385a0c859fc2cf616770,0x6fc2b1e155f0a87814df0298e9ea45b0c25f616bf0b5d8520c28ae13eb09b5813232b27e5519422fe84c5adc0b59b5c5abc2d5605a9c86a215bb8051e098b518,0x3c85c2c6692ee2e0e17032b0168b02dfe16fb0b7b816f30b7384bec2dde16eb099f85b9c2dc616df0b6d85b5c2da605b3c20b6585b1c0ee182c6e682be6f0e45,0x5dc02bf09f985608b9b8318f45c3c2e660502e5e172b0b9390b9185c7c2e3617170b89810ac9815630a898532d3cc80a438517c28b613ef09b984dbc2a12845c,0x5d6c817574bc5d4c2e9e2602e96174700b6385a3c2cee08c56812163b0bfc57dc7ab2d3981e00b187717f8045e004ec012b84fdc082e86d782e7eb60b9d90620,0xe1c2412f426ee68ac5cc3c17830bbf85dec2eee1177302ede5602e2605b2cae1358c5dad4f16772bc1215c308565c4c17673417637ab218c4a04fec2b140baf8,0xd385e8c0b9d85a9c022f3e0c179b0bcb804156b0a8b842f2604528c850a318137b212c62b09e9e629f21e2d05e3c2f16158b1f857ec3b803a642ace97a1584c5,0x760d5e414070a018509c28061d8a1022f9617c70be185efc2f5615803a6e63b882f7617b70bd985ebc0b678050242b8e04566c67928c86413ff060bd589ab40b,0xe9817af0b17770ba7817e30bef83f17470bed85f5c2fa640b8d85c5c0b6b85b4c02d26042cf612691a562e2e04cfc2f9e5710c16430215ff215cb08567c21802,0x2f66162ef617530300e0fc600c2ffe17e72169702167f2267182e3605fecae22c8e042c0642b9e10ad1843004ec1abc8280e1d8a05fdc2fe605fbc2fd617e70b,0x5b8604c182c96682c0e68804ec850ab790a8f8546c0a71858296e1180f0c05810a538013b3b146b0a338137f5b05899386f8a3390ff6d23684ecbb14e9013b08,0x50a738460bc30560429560502c4cac28d6137f1c6d09c97629b20276118270c1184607c1340c0d973173f217230b8f85b6c2d5e16ab08c7a85c7c2dde18170b,0xc22b1727085fe0133818530c278509c281e117ff0beb9a2b184b2110c2385ddce600e9843c594c2c1e10502c2818430c1f90c1d85c8c306e18330b279a0b0583,0xbdb84177f4bc502e561727205b8c2dbe57001cc2d361683228c50810099c2cae1613215d308569c53419ec82826140f02185f3442e96430b617d3134097d8615,0xbab90b4fa9e2d0e118d0b2d810b0b90aeb842b560099c833d90dfe0c3d83f18770c3985f9c20c3790b95801cc2ff02670c358504c20c3380fc618c0bf385f4c0,0xa0b84e1c270610ce5194c26e402fc29921c98b5f3fe60bfa2e6ed786ff026727fe3126052edae311e188b0c438620c0fe282e13830ac61fc4dbe0bddb3f17830,0x862cc1bfc099c315e18ab0c538628c283613870c4f8451bc0c4d8cfc625c2e86016b3344237f804ce165f0b0d815770ab98152309344295e48522c0a378141b0,0xfed82e5e05b9c1515e182cce682c46d3257f8c398616c0c63b98ac630c00e9877110b319a0b0f850a758410a5981408997863684d488a5c888c5fb3f18bb0c5b,0x798636c31ae130b0ceac4217f80276398aed8483c56bc2004ae157b00a6b8418d3214cf04e7227da8523c0283e138b0319e14262642616561332852a69831960,0x57eac4d17f9fbc80a6d90c81863fc31f618f70c79863bc08c75813170c7384639c908c4b8618c8607d6c5fbc2fd656805d6c73118e30c6f85c9eb87fcc5d1c0b,0xf8483c56cd4c0095c2afe1053bc8534c139489f1104149320508c271e13330987840989009b0a4cae7ab18e708c8b8644c321e190b02098c8383fe62e9605a2c,0x250c938648c897952255e8563ed202ae4a8323e191b054107d240157031ce431960fc626c30ced78c138608c2fee17f3022ebe16f709879020589caff79398ae,0x329e0652c029a219472bc194372320327e064ec0c9b90c9999e9a2b39d3d04c1134e67232864bc32567d]) (by decide+kernel)
def stopd9_4:=stops 40 [0x38bf9490bf0090be0090bf0af485fc4485f885a42dc3ac7f0eb485fee1fd26e2fc2d47f0b5485f8468fe90234bf1271fc49d217e40a3fa42052fc20fe905b4bf,0x2e10b2fc42c717e0042cbf4231fcac47f1551f45547f4828bf7490bf9c90bf3490bf3890bb0490bb1090bf5c90bfcc90bf2c90bf4c90be4c90bf48]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 1581 1620 [0x951cc15b4132e0a02a4212f0a2cfca03c14e084cbcc56d0ad04e6219b91a85115856ee0eb9ebfe9afa224a4442774045e14c9158a6850a88015771b218842504,0xc228545102593a6ff9179a5a3b6145f32de4c592887601f783a99282e849500b34e16da7d8c160512776e52715950514132892f4512b6965730f9704ed0a8a33,0xefa2098274ee54239a01d3143d3a2838e821529710634209855650a8a9c2b8132bce1132e2bd3c477009bc29ec915a77ba42ae8fe31bd9970a85a08615a140fb,0xd32e19bfd9c42702890504e225e57726739c92460f93fd16be7e19b2511bfc0f4ffc2f9d254e0bf1254274e15e83382ee9481412802ae4f014a23d8024421583,0x73023b93c5705c8942a88e607453456b996da7a784c3d7456185045051b211cc0f409558e814114e16d8a104c573dce5932e0aed053c2122bf8c87469db642,0xef539ebaeab6af5fa0bbdd0440a021b1f5cf1e84c7684545b277a2aca3174db4054e9c4026f0ee3504561412a70b3d1dc026f02efa082081e2b07709a0a7463d,0x1482b4281bca9093c4e346145e305ec6880260a9268452b34b4bb3469021b68f291d2ca07af2024b0159d3fa315652a74aae842bc021b0799227515496395ea0,0x42a213a7418568514270a202504a3d9c8f6328a7bbd4e02938a4ea5eaaeb4ec6ecaecbed9ee9e8be1d6fa608984a440436e5d2064092ced575a74aacb5fa0934,0xb3a8167428009b14d202cfc898912680a2f4f5fd15652874a200e6102010d900ab8a7ab2274e495325c9fec793e72745022b2a9325491223b804de247931d8aa,0x84e12e4a9eaaea74d15a7093d3274102938238d1f527513ae676a952bc9456201378771a8a3a92a89386f5ce4f12289fa02226956d3b3c86277d79d2ff400731,0xe914e82cac22ae509d4eea3ff59e8119c2620026ca980ab810a0a5ea70028c010d867fbd101e2689f39b542a3e949d90c1104c4200ab8a790a15a20c2b428265,0xcab6cf2924b795921311ef101f333cbd93064055c7bc2e6509d2710b237b47c622884204420028c010d93a023280ab9089cfda44e9fa3129eb7ea1136966ca37,0x2d0c5f489f158546ed39c30ad0a6ca8c055c63a014603dd73d374899ef2dd900a32e3a500ab81ecc9f9caf44082f1001460086c00aba23453741786368d3d441,0x45d5bd4f7b33aa509102513374dfd0889a792f22b149f20168e2fe44f8ee8a0838f63121eace8f3b2fb27ca0ab2f7777d74879096927e4a992be464e9404de0,0x4269cc4a2b8b975e9fcc5715728c88154c0b4b183227c31ef412ae4a65edb086911583434a033444a0c129092f3a70cd0b213a1e72f737421a4456a74a048fa3,0x2d3c68489f2e3562268201bf815dd13854ed0a175f428959b44e3cd0465056210bfc021b06f423ea0a2a6b9d375a3fe814597a2ae53943734f2f2d10a05c6db3,0x231055697572ee21509c422a2abe9e5dc42a138849c563b88ae3413e881bf8af573ade888597414be8f0e8cc1295e73d24862ebd0515322ae609a7a0026c5310,0xc280ccb2568280410b4eec9ebedb462c01e300446764ff71c57312c94423012d8889585771171a280ab6ad0f5d2ee9be1343fdb40884e4c60542ac7749be81fc,0xd42812e82014f8028721ff94e8e7e550401e7004a6437fa344ec9bf]) (by decide+kernel)
def stopd9_5:=stops 40 [0x5a217f11317f10717f2a217e02217e38a3fc41c52fc43c7f17d1fc5f6217e20e3fc40af2bc63c7f18f885fc41e32ee20e79761be3f86fc42fcd08596e21620bf,0x6185793e18615e5fcdf8fe13a2f84e8fe13a15e4f84e85797f37a3f8e18fe38615e5f95e85797657615e5dad78ff10515f12717e6a217e32215f10417eba217e,0x1863f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1378 1850 [0x5a9806fc2692f2a03c29544e826731022028d08a59282a234efddc85b8c8f4b757b9568ad3de835ed113b7d1dbc0293004d6f78ffcc744493fbc29a29d3da71,0xd373e62ced145097a28812fb9d27003fc50138c4fa00a1bfc9008dc3bf3289c5024207a4e9c4e03ae04138814ee5e6203a62a280df8312689cc4e79aefe43d3e,0xa5ea57d92881563b95081403a6287b4e65104a057a13042a112af2c9f62502b69cc0f04567348e630e62ced145097a2a023773a711402e317e85fe9d2012f801,0x78289ccee51f3c8710031e69cc0f437fce64fa63ad07f4081b72f49a00cd8a2c6dcbc7f0bd9aa64581e831bc0f7e019b5ff15a7099401477342e6813b45629d3,0x245ff03ce6268031e0454201281428644d693af03d063981f0c039e018f0aca3ff4e0ffcd0031e0a88a1f1890ee54239a01d3143c018f22824e821454c42600c,0xc01e32eea405b3941e87e4d2e79183f942ff96ce78fa10b2f0b6e9e69f28fee43f9fcd3dff033d2d3d587e03a62a1dcbcc3c16f4a2134265ff10a5443d4dd39e,0x44408a0a0fed0de3ce8425e0fe1b925912b5990e2747004bb13e651fc565118913a74204dfc02f1d1d393451db3230b74bf43f07f09825729fa0828088c29e8e,0x71009ec15a6fe5fa5b0089c00ed81fc45ff03d1cd0031e001473446fe0ec687a0129801e704e674d704400df9383f9cc014704ce6079ce083fbfe010f801ef01,0xbc1d13e25cca02b612e313a108dfc1282178e37128cde829c799ec015b0141388dfc265095d398050e00a7c00df84fa7045609533800b180a63a9ba5093d39a7,0x884d07cb8adbb900cddcd0ac2b42802b66725fd18820056c0b6d90e2b1b80df81f1c84dd63d2d89310a3ca85de7dbc1404d622f402e30052695d9780df9a5cef,0x649d00d0d5ba2b09a7ef3111f047700afc33ebf4408ac9f5a24da42174a7356732812e9ce515bf2b7f27942074e610ba3b8051e06a74d72a683184bc2dd576f4,0x6306743513a74007f8a877e62ced053a71dca00e9b988819fce81201c70089c4d15940f69cca233a42258c40126c4ba917ecbcd74f79b7a5581e063b81f3c093,0xe2ce20847f08ed74cfee3e8c9f798b4487f285aef464fa0b3a263fc0e8250074dcc77113a74212b423981e5111408741114670aada0f0721c5e418938ac148e,0x541e2a630147232f5235267e72d3cc0e37078a108421084228746050299f884210847303c113877a270ad4d1169f3103f8c69084e028e45be8884b4e32501c66,0x540fe08fc91f39b9e6071d83c9a6f83fa0451f4d102cdf4ef517798028e23d12a847a07ba8fa20051c08ba26028e04a00e9b98ee209f3f40900a38044e9067e,0x42108a05058847303c145b61521fc26540a1080b74a0b11cc0f10a7b6ca]) (by decide+kernel)
def stopd9_6:=stops 40 [0x645f8008d2fc30ee187f0c00b70c00bf005f65f806c5fa81fd4002fc70fe00717c00717e15f38bf3415e5f857882fd705797e582bcbf0af1c5f800af2fc30c5f,0xc005f80385d82005d80105fae005f80cc5f80c85f96005fca005f4a004fca005fa61fc02627c0262fe80fe02817e0041cbf643b80645b80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 2276 2006 [0x623f8ac7e6c0fcb87e4caf1f16fe4bc08748f41fc766fa00f1802230028e1f8f08fe029a08fc5909a0fc387e0c2088fbf87dec2123f20b39b9e6071f83c9947f,0x7eac0a7a08fb5ba300a7c0143813a83f4e1f8b0fb39a3f8f9c7e8c0aba1311ae804f61dc47feafa184c230051c00f380253341f9f13683fa6800e6100891e92,0xafc3b80814e8fdf816887eec05ba131f734c62014787740b392f1fa7081f6f5bc8f630056c7bcc740293004d62608056c33da6fe9474f63f6e1fb30860fd783,0x4bc2843ff61ff70b0ca1ff30ff787fac3fce010e01796b63fc61fdf131fdb00346b9d04ea47f5c21347677d4fe3fa60309c0fe787f2c3f8e1fc3080fbba2310,0xac1013804bc4046201f21fdbe4036001a3100b8804c401e200b0224d110038504006b60fff81133a42392b099274c47333cd4805f80e47070e4347031ec0fa60,0x8028e0d2a609937f803ce0217c40be6f83f902d8806c00346205710298813c40960449a09023848810c400648080fc2203b101ba9a0b64066080bc3ffe4e6480,0x8b10438820c40fe207b103b881cc40de206b10338818c801ff015980b9716e7f11fe3101987f7c3533f4203ce1be0a2043040b6201b00a38346911025300f389,0x415e20ab0414e20a3104f93b209b2007fc01599a22a88b6240661fdf104b801674fea1d28dcde539849cc480ff84392dac0c277b863fa7f2610498823c02ce20,0x6d82e5c0ff189fc01674eea3524f2f9397901ff072780acc9bfec2ddd3f8906b820d310678832c418e0830c02ce20bf0417668416e6803fe0993f9059801670,0x463be3b27f211f108dad8908b8844c421e210b10838840c41fe0167107d83083dcd083ccd007fc056626a7f1402ce4b99077820eb10738838ded5906f801ff09,0x6b72c853cd0852c47e2428e1042a21b25e32b9690e53479fc1f5c4c850c013b884fc427621371099802ef0055e53fa02e5dec2f2c13212f004ee084ac8849c42,0x2de216b25924421673b42ef81099ad90378819c87fbc406e1fe709020820a10e570882c216703b05e40c635f9a4a1642c67613215f10ad8855da64db009dc42a,0xe04326218f2218b0104f80861c043060ff20370ff3885fc226f44e6485ec9d4966cde124f31928650b94325199bbe6f09c2272e9e564396c4f21774b1642e644,0x109bad9039881ac7f8ff9880ec3fd625a4090e18bde4486fc886ec0b4436e0fa086cc435e443564434e1443460be8867ceeda0c219b34219724210842005dcbb,0xb203b0ff5887bc43d621e70fc98bf33a50c90f18877d77ce11243b639490177072fbbe190607df1fe43ae21d30439e21cb17c871c2ac85bc42c6216b002eeef8,0xf78886c0b25f4d2a41ce64a095b67079cb679390e63222170436621af10d58884c2441e2f9105830881cd0880cd005dc36c87fc10fd8be43ee21f31fe0a21d35,0x5c0972a5d294239912b8894c11278892c43928891c44860be447e159274c9418447668446e4842108400bb8ef9119888bc11159111380838c044460221f07f8f,0xe0c228b34228734144506227f044f612277113984410eb87fcc44de226b0fcb8bf2ba5049133b07922631c9480bb8399ddf0c8703f18ff225f2225b1342ac6ea,0xc873589e456e0584566762c92803ef000ae19e40ee586532922af02c89ac44363be084c8aac454e22a35b176453e229b114b8893c44968725c9974648a4c2451,0xe6f0882c22b3010b7885acec084ec1041881ec2f35f6c870c2c01e30044653f8458e22c321f28ec966c938a64886cec1268284457e22bb205088866b44ddd3c8,0x8ffd880fc3feeb6459e1645d622e7045c60137116f88b6c45ae22d35db3834bb86e489ac42de216b16c8b3cd1d887f5e0b00137116584d7a142a5189bb670690,0x170db23130461e16026e05117dad901f87fdc46162307118187e6c2e4f4e425d873984322c0fce0137117f88bec117b88bcc2c8bbc87604b60213f0410e207f0,0x88f88019b1045897d2e83f846864467e233b1df1d84c8cdc4666232f5b16208cac464e4045fe1ffb11918858c839dcee191e07eb009b95918f845a2231b3b123,0x2d810dd88d3c21347601e192082cc88d2d1e049e07f0b9d0582d05db07f4150066dee086d91a3866ce84cdd3381cf1f21cf640336f78eb980fe1177821c710b9,0x49e235f216fe46a61235b4bc64744844dd13814f1d21cfe0093c0fde6646ae235303f8f3048bdc117988adc439e217710e5a580efe042860824c411e024f207f,0x17841fc67237b223774bc447f68049e23730a23574bc7f1179c064581e8324c0fe6024f0b45646de0991b581ff98fe8116da0b411b387f03c3338211b187f680,0x46b2bed9001843b07f123933442baa7a011ac2108e3cd08e2d5f10800c22b24c8d5c07e117f8421d72b808d615e10218b6470e238303f8ec8dfc00f18022310,0x39f0a1119188c0c11378879cae021c4bfead82bd3c089c03b6204368b20fe53ef368ada69403b600227094f1239b3423970235851492646a60fc48bec10e995c,0x468e2307043d657057824f87ffc2403605a23bb0476e03f23b36b91d7898ec15e9e04461d803c626908578093e23ab11d3900fff81022d2d38d9103a0c247462,0xb11f9ad4923ef11f588f9c47c648449a223df0a23db11eb88f4c479e14808c2c221ef10bfa9a0b6412e1164da3ba78888f2cd08f1c093e4478623bf13235b07e,0x9e3243a1c00ae0c974fe46e6235f73e8efb91ff88fec82c8c220e3104f848fdc5b1591658221f10c1845e2d600ae027b7b85e78851d3fa6f90238801c3ffe205,0x43b3b243773fba090cc485e448564484eb68908c0b0907c2f0906c482e0904c18849a0903cd0902dad08477d0480e1d8a2047100388f7c2059d826480641e6e7,0x231840a05d8f7fdc5922f82616ce49fb622416697a7c916c3ced848ae764fe8d7b5074589e2c888c430e773febed92298593f92278912c12238984886b6487e2,0x91dc8304135883f829089069e7b9a4471732f03a3c24f991b187f15918785824227b1115887ec431e8fa25fbf93f8a9792399048de091ac48ce12dfb93024231,0x248f3403d312458090ac0490e24830843b3be48fe247b338db40613913fb44082ca27372cb4e2a440e930934223271189857e6d913f888bc43fe219300879fc4,0x4124b92437389901eb20e9757e7f07f71323770062e08cadef22831119801f3005c61041b6f637c926c018b84492e3be3b1108f8846c12498b604e7f26048de0,0x88e2c46f623670feac8c5caf4915d88a1c446e220310cb8580f182f4c429620f3105b805fc03ce204b1005803171253adcb24a334249f57e3f04901d3fa2d854,0x7f24bf0111892ec125b892cc892bc0228927c48f642d04902c911cb88e2c4096200b11f188f1c474e1fd03944a6e19c024592558078c1936080700bfaff91cb,0xf100788f9c479623ab0a05288cdc137fcbb0c9f04058060d7fc8e6c471e1fd5918d95d922bf1145888ec440e219b3b0bd710a7883dc4176018300a38813c401e,0x8a09927191af18fd1b7e6fe924df126d8935c1310e9b4b8b4447e219f12698b6499e24cb3b00bdb3320fb105f80931c498641251891fc204481e08e6c471e204,0x24ef5b24eb12738092bc3b10f]) (by decide+kernel)
def stopd9_7:=stops 40 [0x8894bb9470bb9408bb2311fe5082fd74a2fe5662fe5642fe5162fe5262fa50e27e50e2fc00a2fdd002fc04e2fc02c27c02c2fcd002fc214013e10a00bf0160bf,0x607d303f981c5e981c5f801fcc247f946125fca145fca745f8b98ff285ccbf94b865fca9c5fca585f9a945fca0852fe5582fe50c2fe512b9772]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1478 2158 [0xea30a0410891cd3e49962476205ddb6d0592da8484137691e564113b081d3e4858448668c512f29805ef99afebeeb3c5c93cc5b1d9df2423342709c88a2c79db,0x503127f83e26b8ac8b3c56929188a10700be35b5bd79d42d104c3a9c20b42c7294f1f2ec2dbdeadff6bbabad100b404906140927d916bbaba28c74cf493dc130,0xd89928b8944cec24f3012879a0b416c1087677c930c496644a16412159130f885122b8904c24e8cba53b64a27e4cb41126f2cccee93bacf292227e0eab04a0e2,0xc252b1325273b43b421253ad8490e4850482e12cf74f75d0ee73c9c87578441611258e376017ceb6b3aefa2fd721c30b0078c011194fe12918947cd3cb6b2128,0x8a183adc4f19c12b4112984a6004d867abe9af0253702c870c77c7604a6622a711518252f2104c57f24db4120d85c948759921224f14626baeba2fdff67ba7a2,0x53f34040302fac8ecc0919988cbc4a7609db0fb2f3b3cf192228e0ebb204037bb35cc104c1fd2b08a6c44b629884faaedb058ec24c7125b81120c1713313b948,0x53e225f110ba5d34005f83805f5853d73d02172058db412798953daf4268ec03ab241237912a5a3d03fb4267a484a8ebfecc10a82c950c81fc4ef8ec59c12102,0x1f4522db416824bb0fe0756670424770fed0085c486e4005f8391c9848eddae3f9bd20b2d3b34f17222960ebf0042e080f33bfe47260521057314ac231f3e924,0xada37d12bd8264aee6823b804f601112b987fe4ade23df05ee84ad6684ace2563215e3e8867e9a6ff0255f12ad9026f84aaedfd10094c00f38bdd37f5a12a983,0x135802e300526403e6258f12c599c108571ae4ade2db46f8a10cf681c106f84c7fe01438029f225870ffda12c19a0b4e60786249f099cda3b808ae1a84afe098,0xf256304ab608f8c478e23a72096cc03de025af73c96ac5525c30969cd0968c0b362792c3895cc37c7fe2112bd8567303c41be27c259f12cd8965c12c984f78b8,0x4acebfe4ace0957c247ce23cb11d584974c4b9e007bc4b96021f12ad8079c12e3912e182eb9158031e25bf225bb12db8021f0a25a3004f784f84b1610425635f,0x94c020991cc25eb21dc48fbc00f7912f38087c0803ce0050c80f0978c8977c2043e125db00f78423eb0a0957c028e0063c4bae0b6a4568969c013e613e12c790,0x737c72d098ac01ef0043e404c0625ff021f1484c097ecd1dc028f20497dc0837f92f98770111c153981e73825756d099cda00c7844bde684da7303c96fc1500,0xb4114f076389e27c53f1c884d15881134e607884af6260f084131581325eb12f18256b092b0dfe1397647725df0547700afc184c1616ff260734770107c73b40,0xb5e13e4b36045ff23b70075cf018f341398130d8985c4c2640800a38e60792d584f92cb845b23b3340e04c0e25fb12eb8970c4b2612114895ac223f311d7a9e0,0xb39b06489ac44367603c69fdbf63ba3ad1217018f013118770074c8967c204c987c023ae11dd9a00c785cc3c134018f1cc0f0087c00f782a00c79a7303c971c4,0x76005cc4c6e26331317898ac4c4e10030e3ff81826137c7e773f7f747f2d90e185a0078c89fc1563ba3b8fa0ffefcfc13b2c8bb022300f18983fa565ba7c936e,0x8dff7dcddfbd0017313338998c4cbe265b2420508265767c994c4c9e048992cd1080991c208264367efee8819496822a6141d960e1796263f06518204cdf264c,0x134f8992c0889a6c4d2e6889a4c4d1e268b12abb377ef4164e76490115720ecf0b7c9a1c1026268312a98955c4cfe005cc4cf626771339899bc4cd610030e3ff,0x626c71361bdab26bf028216c4d7626b7002e626b313578ffe00c38304c0dff9d005cc6ecb2524fc390456c030e0ed37ff53ffb0bfb040b9be2089aac4d4e26a3,0x7253696467639f0a4115f00c383b5dffdbe4dfe0817137d89bdc4de626ef137589b9c4dc626df00b989b6c184dae684da668030effedf262805cc97326cf04d9,0x13a389d0c4e7e273b139b89ccc4e5e1272b0613939a13919a0a085b050989c7c24e3644e2e2713138789c2c4e0e104e06afd25537be90f202e63]) (by decide+kernel)
def stopd9_8:=stops 40 [0xbb0438bb1038bf5c38bfcc38bfc838bf2c38bf4c38be4c389f4c38bf943f8728fe1ca38bf1c21e5f8d48e2fc76e2fc29c7f0a71c5f8e26f2fc46c717a3854cbf,0x704c57f04c5f93aa62bd0bd317e1c23f870a62fc7a5317640e98bb1eb1fc50e2fdd0e2fe70e2fd60e27d60e2fcd0e2fc214713e10a38bfb038bf1838bf3838]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 1432 2514 [0xc00f38025326f8a74e2466014e9c6fa2ba12f2c8217dcb41163203b6c24ca02958a9d389a0171806332085f3792df9fdca977e4103b40c1320c27086f25be9c1,0x835e825076a5ef905d2048ac08941b55912b708b383b7c851bc6ff28a7f41dba427824aa68dffa4c846746a476cf5d997ba4428660388453a317c8ed9e8ec49c,0x994c411885cdc1beaabdcdd1d8850dc0702eaf21beb3eaf7377549d5676f91be9d39bfc57f74ff13e0c84c4233f0428537fa7d3e448cc9c42101ed019cc510a2,0x1e194e082701dd9a00a39a15a0870661046111cc014707fa0776b3dd5d80a4a21c23840f84e600a383fd01cf59eeaecfb34348df4e9ccfc2a6ff1141c4a71990,0x12991368b181fd092215c4215e029393fedde96d179288b7c018f1f6c9315a0021f00f7847ce450600a3920cfca8a9a15001dd8a22a80e40051c631228861e6,0x1592a7a795a14149caf0051c6ff27b187fd18ae0af052763ec0d28b4944281f944215da210af0149c9c5100cdb1063f2d045ac80ee3077ee42a0051c22803ce4,0x7738015c19566f86fa73d35293a0b2b0b2748094504082f1000ae009ecb4748296f84ff014c2529c110812824fd4c2136ca1508a1439436d94dd18f473f7df5,0xfe00a39a09bf8271142637cefdf60fe2689f39e7ed04a6d1142637cefdf63b04e6ff04155cad13881704e14e7422742114d0519c5347034c2d22059f8265116f,0x822e600bf20eeb076f84158988111118973e08388b7c0bcb5b26afa01b3aab90e2660f4f789a0171801f30842d89696f96c4102854ed5e82071be13688f3df64,0x28ed2e4511c14079c832bc106e018b00f78d790051c1c6cc5e99f803ce403bea5d030ac65ef9e90d24bc80c581fe1b98ae400d9c9d3b423d6f8a122d8d43729,0x3041d807dc094094c010f8d990051c1c7cc7e9bfd0101aa740c2f19fbefa444933203ee43fc3b316c81298a8333f4501148d2104af4473a9fab3a6c490e4c592,0xc34c9e19f9541714ce806b6d9d202416233f39a768c12828513c50994c1093d04e0a02832cfdf7d1d8d4cfda36a117e9eea9eaee9b5243d31748e9b2289610cb,0x8515c21c9e848cc1368ae6f51ff5b3a404b9339fb4109eff0eef4bacfca5bea23e4a091dc4931a4e7f918845062398ce75e90994c45aca01c32d7dffd2d88514,0x4929653b8a6639917ff6ff146f1bfc8f41174514cc73228b641e5c01e7004a64df13dcedde85260ceea016f0ede90323b012330beb8dffbfca07fa509caecbe8,0x256dbd20641fc2600a38014703ae80871de107e6600c7801336ee90525b10d327eff3bd684fc99402961dfd20e4b6614887a2145f20ef34be7e1301b5d307449,0x8aad82bd3ca044e7ddd8a4022305e6140d7c3b9401db085e794aa4b8615a14133c4f9fc7fe268aca079cd38843ad1df4670e67c210ccf3f02caecbe852673100,0x8614114158c847303c4e8a04fa24eaa7575914210ada088bb83bec96a28dd12473415d65388ac158ea34155b057a7c4eed1214076c00f18287850143270089c2,0xe205704073b2b62afa3ddda41fcb766ff8af6308f4050c17e826f84040454c105725c491c08eca2b126091e8a1dc18c30545122b2108891b84d159cc2822d3c9,0x15c04af16cabddea498f3ca32dd3c0aaf28257982938fe309f43c33de65ff10a5b40914579404af1bf97fcb60113801db30125ff681e8e68bf]) (by decide+kernel)
def stopd9_9:=stops 40 [0xf2c2da5f89d962fc44c7f2c2265fa6145fba4c5fa69c5fa6585f9a4c5f842a62fd3582fc6262fd31c2ec1262ed3082fd7262fd3662fd3642fcb262ff80dfc07f,0x3f47f2c1fa5f8888fe22258bf0bb1fcb05d97e65a3f9632d2fc3ec7f2c1f65f969c5f96585b9a2c5b9a2c5f96385d96045d96105e8518fe5828cb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 1501 2662 [0xd13a71a884e9d237758e9e2a44afc08bd901dfe0f576c893a70452ff93e617fc59c4414e80b2f437fc39d2097a61e4bfe094f03d13bfe051dc01d304ca2e65ff,0xa1c842b4dfc1fc45ff03ce652d84f0076c23989f0444f39e98eea315d3c497a022b87740cf25ca2159413a825cfd27f88c57ce5069d0989174027b0ee23ff6d,0x25b23d39d0056c7bd5f40293004d61ffc2e9329cf05e20076c13da1405a4fe3ffb620d19cf2a71084003984209e00ed93ab62e465a4fe5c680207092f4029f20,0x274501163c8c3c7483922253296965a89e72451cc14076c87f6925a7941d51dbfe02c465fd15a4e03b640146687d13e00f792f90b6da28fc2b42d7c9e171872f,0x5098ec12ff888265681eaf47301000575c64bbfba44c91d29c4b572d74f45228ee43fb572d74a7eafedff0166736e8ac028dd33a27c021f27128bfe54e044e0a,0x832a1312c883b2f158b738401478774d04065e9894269ddb41da78638e8ac048dc130111caf43b854a628fe05825ff103c11a84f11cc56085b284464b94c51ec,0xcc44fd4edb0d8da5b11f59c5627bd00afc3b8141288048ac2b0505b681c521c3b45d1588b9784020f87740a0076caf40113841382aac94f4510b731fef213014,0x9a2bc03072424ea28141591ca28ff1e5ff694f15d17fc401db0af4ce1de8ad814e707587262449c262b6baa9148f53c117f4bc0f0357f9e902117fc4279d03d1,0xfff388017e0e4dceba6f26ddffc367af9149353c1183005f80f0707e78fede4db4f7b7fc40319683da7ebc3e7751cea7402fc1c028ed67bcf4f807e5b1345710,0xf0b002b8082c1423e42a69644502ac798bc9804160503cd5c14bc01059a00ab82c6c950a16362865b83104c015c2b0082c096d04bb7fc0c1cce19edb3fd111f6,0x3f380416009ec3b802b87fe2b1a89a7b2858d83102864ac274e2b2b442400ab811dc027b2ff69ec526c0bc6142b410c2b4282978411b2d24f38ca98525c230e0,0x843dbda1efa12293e0118b7bc3c3c064e7fe5b78ad38512700c9def2a70bcf7b2850a155e9e18568504432bcbe0ca7398ac11ff803a61dc56275114a309865d9,0x40642b2bba289d3a712a713413a315a02e65d093bd0b43047f96f51409ec197e01df0513a7b8d3fb2a74e23ff0c2b42860a95d2ae568970a6da9b7e5d3f192e,0x98da14e81ef914ff53432e5e2915ea12bfa120e118f078980cc71ff4ac052c085d74e151143fe73a2b422850a25e72863a0830e476a453f42d1c12066fd0330c,0x449d0043c25dd042ebc2db0c5bd15882a1ff0052c54274e81429e881a926ac8f5cbd92adcf4242c3b878ba5c332c02de3fe00e187feada274508c14e9d38250c,0x10f35eb6e8ac01c30ac52035b2112f1f99120f27a768aca13e6d045673134f61884f88ac4e2b127e8a02830a144bc5f59565098b987cb814675cda2768ac87,0xa586314d15ae7d1db27d35d41d43de7104faac01c30626e825fd057f211cc0f0070c089cd273c8fe4db4142703c88c983c6d2e05b69c57e71002de2fd31d041,0x9e200e184021e005bc2b123016f0842b105014b0847303d5759750591d3fe8500595826507fa4d701197078f973a2a10a1c69182e338029627d5fd11f7da0a20,0xbf54f5775b759d103a02de1077c8c073024f388cd83c8d2e7fe231341d7e62bd780b784d39805f83c016f3456502b410f994e247ae1ee9fe827bd7dd1]) (by decide+kernel)
def stopd9_10:=stops 40 [0xf93cae2feb0febab17f98515f9a717e6b317e4e63f8f08fe45e3f9048fe5ae3f8cc8fe6363f9ac85ba138fe84a3f8ca8fe3ee3f96145fba2c5f84a8fe58254bf,0x173a2fc4647f5c2325fae4312fc445717eb8c34bf5d38bf5cb0bf34b8bf5c10a5faeb05fae185fae385dae045dae105e86a8feb8354bf5c2a65]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 1317 2806 [0xd5904b7ebf2233e0f2713c070c5826b6162badfcc3fe58a611ef0103c00a58b13c589668216464588e1f72c37161982c135b2de57de28ce74f60588605a1ff2a,0xa78cb19c58c613e0ac4217f804f6067a626e82026610810b17c2e71123de85a58248d3fa08d1850795b58667804cc162d95b06322310614eb437d040f20052c8,0x9a6012b25658e612c971649b9d02591e572c8b1643b98bc56268bfc033322c83163f804ac58f62c771bd4963984b1cc902e5b157cc7dcb1bc73963585717e673,0x9464164f8b26c0a0074c9e591581e667711058e62c5b162384b06dced189f4835d10333341425e8009584410f4cabd7a5e742d3c124e9dd0469c013641e5ea61,0xb87a180b2cc0bcd290ee087fc41034e426595e10f14ab49dc3cfc805002ae17be9a523c72f24ab10f3b3b879b95e02ae2cab069c8594e4f34b3c53b80ab85605,0xb33c2b2ccb01e24f9cc40ae2041e2bcb31c598612cbf34770074c27c419c4ffa11af4f0c8bb87a39059762cb707fd5965190596e42165b9dd0ac052c0ab6ad0b,0xae6703d0a7c5659e6004cc59de09f32ceb16738568109cd01e219d3bd224f8259c611af07a79059be0b36c59ae140908220b51a323bf2d39c11ab087a5916698,0x38269f68810f5d1db906f5c29b6d781e853e2b2d03002562cff04f98967d90ad1cd01e214134f967b834247725dd9046cc80f5307100ad8400999215b06f4c29,0x3e204b36c33ce62b0052cd04676c2689f39b43fe7396898537c3bf93d084f9cc0e59ae116878133878ffc45a160074c3ba7c33e65e3b536c11b77310f5707968,0x6078302c5a46102841fccff7229e66a046ec283d8c1eb610507ff25a3e2d1b168b8043cfe2ce22004ac979ecbdd991bdb0a77840f1168780b37c2b173004ac22,0x5ac6023b732d5f16adbfe92d5716a98b53cacb52c015b8090d3fb7c303c18162605a8e008ec5a862d3f169d8b4dc5a6610802b7004862d2f169582d271693900,0xc5b0e2d8316bf8b5ec5aee2d73011d8b5bc185ad6685ace68056e11239492596927fc2e4023b6b73ae4ff13fd48a7b812c72046fc056e41ece0f5f01218273f8,0x462d9f05b362d9716cb82d8f060fef207b583b49fda235c45b2600a7c80287210102d8f08303c18160384c5227d93f837c02870053e19590215c185a46040b62,0x16e5a985b8e2dc37b2dbf05b76057a78616db9a16d985785b3633a75a9fda40f6f01bb81fc7fe731588b6bc00e9877102dab1cf2da70842001cc2104f00ddc5b,0x8b73c222db316cf830ac13de2d671695bc747624081dfa48a7f82ddb014f801df096eb9af4b74c5b9e2d9b16cb8215c169382db4fd6453ec08e1907b993ff4d1,0x716f9826530104b7bc05ba2b0b74c5ba645b6e2da30617827cc5ad62d2f77e8ebc8103bf39150308101801df16f580a1c9f0b79c8b78c07ba2b45bbe01416e7,0x543fe130b82c8b5ec2a1e41d0029668038604b5dceb497038265302e0334b7b445ae6150b0d327a10ace61505c12dff0acb7ec05bee3996ef9a0141812d6f215,0xc096998b8ac1329b41684f2d8314d201c30029668233be2e270ac10cb96bf9d59151301c41ff04029f0050e402de41711bd970f8b86c170b85080b84c2b2e0f0,0xe29a4ac014b341ffe4b90c2b3db445a7610f2e07fc029f0050e0b88decb8fc5c760b8dc2002de2c2f171782e0f35efb104c2e3322d3720e8565c5e0052cd0070,0x7004cc5c4e2e1317018b7fc5bde2de3085bae1075241719c471c1eee27a400a5840a055ebd07fcb0bc269cc0f0052c05c8e683ff4a2e4316178b75c0849e5a7,0x27da202dbb16c3bb75a]) (by decide+kernel)
def stopd9_11:=stops 40 [0x105f88385d82105df41ffa082fc410497e2d620bf1012a5fea1ff5082fc417f97ea87f5420bf103565f8798fe1e620bf10d8bf5c3c25f8e68feb8734bf5c28bf,0x1007f0b91fc4b47f08f1fce4e2ecd1c2efd0f60851560a7176681176301156487b1028bf7420bf1138bf10b0bf3420bf085105f88b05f8c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 1975 2962 [0x3e1c7eca08040e04110aca8013302252a719284c1c130a978798780998e6d0081cd1062aec3eb40e0099802071ccd75a26893ac7a894807109f040256417d941,0x151f9407ad1e536213ffb42b50dc11cb00f5843ded5f9fc265006ac9c02ef0055e0b9305c782813289f0bef4e0177802af6c1237fd88040e39b44b3b17a0749,0x139caf1be3ff159ccad1dc01d3505223bd205ce15a14de4f69d3a646f96c4fa73de0135802930ffc215c5b084713105cff3ca8117a09e09ce4c3ad1beb19ec52,0xe7ca8029b016b86fc1e871b40b9305c7bd8cb48547e501eb094db4f64c29cf05e20143c13da14113fdb4e00ad8f7940293004d65a6513ffb1285057a78615a14,0x1cb7e7f0b9305c7830aef4ed0ad11be6750191482d954111cf07bf8dc213c10966f84caef01cb0f3f80a383e13fbd0053602d70b7c085b140499401cb050a142,0x4b7b2a74e9c072c50c2b42b4029b016b90b914591bfc0cf05200e587a0c384e12d3023a6029b20f83016b8214cdf2614072dcd38e118a9d594029b016b8217d0,0xa320f8b1b3fe10c667973f6f2a460cab811fbc500146103bf09ffc7d43dcf8b9efbb65bd9fda13783cfef10f8757c070c096f0a1ef43d05e20296b7fbd384c01,0xc230251cf70a9b8476c1f1e52c47bc3fe0a296f450fa12b6d12f6150ad0a6d08f7803e633f518929ff119946a7d93ccfb4960f4381c1f04ca39e61533023ae00,0x9604a5bc2fbc35250081e0028c2cfa33c01c35b296f0ff803e605384fd8fbca1413fe8b79cd3b42b448cc9014b20c2b4281df908f781e1ff6d66b992de0f4581,0x5bc2573ec4d78dbb78a9dbde83e5c6c05bc10ce4509a178dbc38cf625347bcffb6ee7d4fefbb6191f880a01468f29b110014b7b486a1bb3c11df087c9abe02,0x8004cdec44056cce6cdc11e34bc3e6d5f013302b988056c206ba47c97b9ecfe89f004ac7bca00f9802e32709fb13ead96f41af12d9005bc80ff880526009adef,0xb8c01f38012b0815b015b0f47870ac2a8e8f823ce9787cfb7f086b0095848a138f1e7f09f0056c3cc4868c4cf4416fe2227dc7481d27773f4bbeeda670056c,0xc41c80ef96f5c7428cd17b3bb47a17a6afd102a004ac2268aca240b84ab3a4056c0e178552cce0780256284f985b41440f9cd12f9012b002b6116c0af4a5bc4d,0xd43df79112040665d7bd0a374aed3ed6e85ebae74015b1409ac513a280a08494ce4525ca5cd9a566d0911c330aa784a2113e108ce3015b23737197e9cedbc0a4,0xf78141a5c0507ede23d2642aae284fde283e8c2050608a70bc1129ed3fbc54d267d7dd417b60f89c411129bca17697466999b5250e1b8554c8228c851a921d39,0xf7b44e3a2b6083116f2780a976f155b023d6141f4e1035b0455844220444bca639ec4eb3c2f7c6ca5b3de00f98035b342632e6127edbc79fb2d942e3b7a01685,0xef005f907d7839ff08b32280b783e8d714624167ab1020e22e3b9f10be35b688050268cba00e193b536ede509fbd07d5abe038608af0bcb7893a2d0052c00e18,0x5bf781def73e2f0be75b3ff6f00a4c013590a14a9f69c2930fffbc48cb79442da1108f7803e6b8d7c66d028f202a0ca8527fc069fc13288b6092f1cfb0aaf811,0x95a167444004d8a6fba33ca5bc3fe00f98f7a014b21377d94276c7de8052c95b2de8d71449f780b7a5c77e75c6e39b76f15637bd07d98380b7822dc2f2de22f2,0x56c28a13b606e2af6a608fba5e1f76af845f85730400998015b02ae94c31ef7276d9efb643a53a08052ca2ca013782e33823e6009b20fb757c052c1176678ce0,0x3cc483f2456f441074303a051d8cfdcf85f5922d86c652de26805c600e4c202566a2a1138f1df709f042a5bca8015b0803e600b8c21883a27f20266108d55280,0x2bc6419ae0a3f24e9c08dc9cbf4e041e01d3245b696f417e80ad80e4cd1419012b0231725592ad80ad81e97338e1d855fd4c11fb005f83efc1c230c02560056c,0xc9c979c8af995871814780cdf052780b9c5044dd29e450864e5ef9abe6f3915ef2be671819b8336c1496033f144e8a23e94929344a448c84bd93574de12870fc,0x55601a180193153f32dc6022dfa8509a49304910a74506718294c29d5cc6015f815494e01878a2c464e33c64e9c23280889c52e415750aa12849c6a0c2c1e4e,0x3a6148812bf2357305cd95386c88e23858ac219d60a5b0a70097c152700c6c501433ba47f18877d2f64055a906a26069b1670891c430b1384c74506738295c2,0x1400e98770c425a2b141c6a3f5a805cc525213c6856238c1639289f28b338a33ce17708ca28a0b0489f21f50962928d438594c50561d28163713c5631bb89d1,0x92ba05061030c4ac5655819de0994770fc74b867980a0cd112ba68489b998624c567169142cd6770fc34b961894e62b2556082859acee06778a133982705eac2,0x35e8889c3564277501a78508587a4269dbb98664c567169563d3642ce60fcb3b867b829ac069e53ba143467d95008]) (by decide+kernel)
def stopd9_12:=stops 40 [0xe68517e69d17e6a716e6a717e1a63f9a0d32fc444d17e26e3f9a1372fcd6e2fc9acd17e10e3f9a0872fcd04296f387f1ad1fc6bc7f42b1fcaac7f5db1fc98c7f,0x3623f8d8ce2fc5c47f1719c5fce1852fc79c7f1e79c5fce08d2fe72c2dcd0fe1563e8558ff487ea43f89e8fc27a3f9a2ab2ffc0fe6bc17]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 1118 2356 [0x29421e4f056062d6316704f9a140a4202ead8843c9e0ac0c58c62be09f340d40284428df6bc93bd6d07e78433ec14de04a32b1dc41803918ad9a8c55c844c2db,0x5860362e070152ba5b937a4df94ee1fa697123726fcb72209158c5dc29dc0cff18b98262b10dfc6271e9418b781400e9877024f70ac500a0c05cd41ae1279879,0x14ee02c318c1903500a1135f6c440afc2b0c60cee00a5804a0cd0448ac9580a5bd8a0c5fc0bb85ea601c3014719127d95819fe0998bd8770fd74b86818070cd1,0xb600d0b18d181123353f2858633e0c61c6106a7e4c66c0f0b213031244215ef528c65c632631830098c790161842218bf84c62c18c3856d5a316f07ed9dc341c,0x68830c3fcd0c21c07b63023170582d1304f7e27bb12fb84a5c0b6325f49a9e78c9e1a447fc1fbe09a76ad0fe252e40b5ccc69c3e922456de678792724421d807,0xc6fc8c62c611631bb04c384912771892d25e6bef72200a3c3ba37f86376a7e4489d53289ecc1ff31b72123371122b31b312fd87700a3c81319b02031af06356,0x5bc31cb2318f1849845856115cf84204d7115dd83fe915cd8b84c8b0ac1ff04638e0c70c0af4f0c310334308f02c395e51d688a41fc473158b0490074c3b894f,0x76c9a256231d7063a668218620e68612e048f05c1e4571e28ef12858b7b17224060fe313c29ecbde1ff145bc79fb0014b02211ef0123c1ff2c2b18e79a086859,0xe31af1bbc81d068982a1d9f05663d6031e718f1842b31d309f02bbf18e18c6ac1bc481c0d0f05419de26216309b242242096c42120707f392b0aeec63bedee4c,0x9c8c09c20a2e04c7cc8422a5b0928784c7bc1346eb2ac7987868b82a2c0a2e39b456614631cb00a2e02bc70637e319f34dda5074ace6613e31d709f02bc30638,0xaf0346c640600a5c2b0418158b85c2161b38aca252b128d8c7fcacc7ecee20acd673f907f0c7dc2801d3228f312958946c2b03fbcee22398d44ac31eb268acc2,0x73b99098c83c052e10605e2e1b0a454be278313bf897fca6d99ee55ee73ba487fb9dc3fcc9068f85e151e4052e262466320b0917847f9ee55ee92ee00e98c81c,0xc3ffcee645e322b19138c88c3bab147ffd8820a2b0b17118562051ee251f20ffb3b81a3609990f80d230549805bc083033170f90152f8c86d584cdb2af739321,0x4c320af5c191f9a6d32191d95b318318cb8c8dcad0630631833b8ac43fe0246609893b841892ac4771977028f21056162c3f1919805bc054c628fb13018948ca,0x878c2bcce37da2b39e472d1dc01d31297a2191047700afcd118ed84a0c099219230ab0192381762499218a1e6d820b94120a04205089af6d08019dc349c15360,0x4da8cfc475e0919b679108dfe07806958c95c08915ac494d11bfc324f5892208985980c94c53f7b9324f04cd966d86496671594bb802bf0ee24564647631db18,0x81e17cf8af6c589e014b01299817109078402c01a5604c96c8118ef80b13c00a5934dfe622630b7181b8482a670117246482e33d993b4489058401c4f5637f5e,0x647e31df188b8c2ecce28014b0628157ec441ff044d39]) (by decide+kernel)
def stopd9_13:=stops 23 [0xffd8517f087f8428bf1871fc61c517ee8515e2a23f8a8ba2fc5bc7f16f745f87a8fee83d4bf42d1fd0b5d17f38517eea717e19e3f867ce2fe72ed97f38254bf,0x2ce3f8b38a2ffb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 835 3042 [0x64de09f30f0d2f0551814ec6186409935867464ce1004da993c51cc5664be014ec64a6324702731084193184562617e0325f16f3d24014b19f21d736c105ca0a,0xc42042e61c30cb34a6069982a9c0a6e33244f8c65867ac064f63277022b1599318319e9a07437b9b9cc56552d86098639181d8414ec850264e64a44ebe959056,0xbe7e810f00d376b99498ca3c047ee600a38ca2c9539a1de15566613a6213e650ed71be00c7902194190537739803a610f12a524018f0a001470bb4103cc9fc27,0x27cca8c750ca7c65366885c79870133194580051c607e6a68265c828d2a3c98b4e2f208716c319ea60909b9880783869d82abc047e014704c42102038ae32970,0x430635c07034fc157677a7c32a30103842108cacc06448ac423981e0103917df840266128b252721957834dc130caac654e0438be18d3530485dcc404c1c04cc,0x14fc6348a35ed994581c630c73840f41a860abf029f95f332630854423981e0982184caec0644820993209494838ae09995b85631b6121b080b908e62b0c32a,0x7fc71ec25ff030cf0cbd76ae7143fb3bfe220cb2c8641c1febd730f10cb1c15a613e6b8b3bfe0e3b863ac80f0a885704cb0c0fe657e32bf7356840dbd70ca8c8,0x582b0cceffa1ff9a561977871bc65d632e71971a58880352ccccb7c65b64d05996b8016b19698cafc1332bf7340ae2041e2af683f83c1e132cf34770074cd1c9,0xb589a8723f892b33130e398cc3c6616330719818cbfc2c41e1a9e32fb197b8cbcc02d6e63f818698496220fe8016b18b2863d0fe99c71fc31e618ef2e61e00b,0xc0256416f331709f32d31961b9864ee31e30b4090fe021823a87526802d631244114397b65ee997665e91fda0e438720c31f618f70b0487dcc406c21aa60ac70,0xf83c332f06a7827ecccac664e0acf0095850ba30d70889f400ad8441991b3e6048a4211872025604063c056c0e45863fdafe61e663e0352c15a68f331b67c2b2,0xf0355c15ce057b0ace60662e32d708327b18f3ade812015b073402564f820ccdc66662fe7d8824fe88c29012b212852d14cb93484b41c8f0c81ade0911b9880,0xc7ac212b423981e6096104ccfc05fc82228f9569038e604ccec244e1023230db081302411c6f0c838]) (by decide+kernel)
def stop_d_9:=(((stopd9_0++(stopd9_1++stopd9_2))++((stopd9_3++stopd9_4)++(stopd9_5++stopd9_6)))++((stopd9_7++(stopd9_8++stopd9_9))++((stopd9_10++stopd9_11)++(stopd9_12++stopd9_13))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA stopl9_0 (LA stopl9_1 stopl9_2)) (LA (LA stopl9_3 stopl9_4) (LA stopl9_5 stopl9_6))) (LA (LA stopl9_7 (LA stopl9_8 stopl9_9)) (LA (LA stopl9_10 stopl9_11) (LA stopl9_12 stopl9_13))))
def stop_x_9:=toC256 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:543=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 29 [0x287f743fce1fd60fe687f0851fec0fe307f383d821ec40feb87fcc3fe41fcb0fe987f1c3fca1fc00fe15e3fc41fc42c7f483f841fc2a47f3c3d941edf0fe807f,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=543) (nx:=stop_x_9) (stoph 1512 469 [0x9d3a62e413854e95950a44a4f250f5ff8953a74e250c2b42b453655092a74e9d2e1209c2a74aca291f92a7f22b54954192bc6ffd38b2c953854de5153992bff1,0xda492a77753dafd5f24ab6cb73254e9d3854e144e153a76124a9d392ec0eafd2568655592a74e9d9d928615a15a0a2bff42938cbc9538555a5154995dd7fe54e,0x8614115331251278e4ae5c819f22270aaca1c7a3ff04505274e2b0a9da3037d771975bf91109d0274e8ab3a9ef75f5c194e3b8ffd3ab2854e1524e15022854e9,0xa74e830ad0a284e14404a09153a74e29db75bf4297474f57be953229d3a74e9c4a9d4f55747776a7df4a9e1d956549d3a74e9d3937f24a9d3a74e9d5f466bbf1,0xd3b47214a7edeeab3d7512121e51c9a331e4a74e9c8f24a2b59d138829e290a3b916c940a49e69e2f95656884e21151516effea269c488e475e5dc7fe9cff558,0x94c32022748159507895165c9420ea81d15849ca0a990f269d3a74e9c94a4b742af44eac4568fc4979c872068c947fe2b1289d5a282524c8089d26920c944149,0x5a15a0a4e145388848d632dd2fd2a737d16bd8fdb5db7d24a493927242ba659931244d8941a67f2a74e3fb6ea74f73a54e9d59492a65a934e4a9e7f2a713ab40,0xa2a7454e13d24d5a74e9ea092c852512a364a150ad0ad277912822923ff4e1453a141197e95391e92e93e9494c8eede95f2183337486bccf52254e9d3a712861,0x220a9d4754f68f6976c7478f484925a4cf936243aa68b94024515950e5be54fd51d4f65cf3ea726a4a9d594a0a69d97fe544e4a9d3b7cb07b0ba63b03a67a4ee,0xf92ce4b493b64f691089ad6447a6c894bbb7bb7fa9d3968c96ea9fbd02991227564ec292a27592d5735f48291251ff94ebbe8953a74e9c4a185685682938514e,0x4e220c2b428620a020914eb0edaeeee9172aca394eabc956f92a73064fb9045a5dd2c9abe54297fe54e9d389430ad0ad05270a29d0a39d3bd3dd8ddbddbfd048,0x9f67f7cf48d96873ca412ac4f2455190f450a15145ff8825d454fa134772fb94aca3112153eb8cf30a210b3b23bcba434a52a524e3b8ffd3ab4e9d3a74e9d3a7,0xf9dea74e274e9ba5569d3a7129d42b42b4404651109d7992b23254ed7b47befa47c95d37b498d26dc9d32914a5d227d36b4aa73684bff289c502585c822d0509,0xc953a74e250c2b42b4420ecae888b7defd2864b5935244ec940650f952255491649c12579917065ffa7d1a55f53b4e953ab297e4de5263affd3b51254ec9495f,0x19c4244e8e8d775268ac74d3d2164ae930e451d955255b432e04e5d268b25bb64a2745011551aaea168353a965e903255497f3a04a332a84ab2e692ce4b77398,0x42bd6bd140970e919259c9952adc882f922c8487b512e3cdc329c773419afd1ffa9f2ad3d9e69c263104bacba204536748892be4c693fe55aaf29d8a97768a5c,0x4955492a7e7d23a4b693324f1956844a3d2954abd2afc83012eec9ce332d5cb953bbca76882fd6fd10229c7a46491b25a4995265cab4ec7cbbb4f2e34e8f2804,0x9928e4a493324e1938a52e92d4ca7065e09de24a26bd26252ee3ff4e9d3ab2bd2a74e11e4631a798d1d42dd686ba284f87a53dd7dd26f44abd075775f4124ea0,0x450ebb6ba6ae88090d20912b257c9b1276ca292295ca9b2c04834722daca7365ec914ead474b5196e97e8ef974f7e953f1129d6892a75664a150bbb3ba8f5d08,0xa2e8d3a95a71041fbfc8843b9ba480907b73a85dfa9380ffea113525a49b52794825529d3a79229d2b8cab1a49e6db487b9d2f6cf2d29f2333d35d418c3ad1a7,0xbabe778a969d4c917220a29a4c0939a4fe9e2a44f6457a58195636922e3487bbd2fecf533c54c462b79d13a1347732190fdd13f4b29d2c94ea14f308f8292931,0x88c23d55d568111bbc54e47207f352fb9]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
def stop_x_10:=toC256 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:29=stop_d_10.length:=rfl
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=29) (nx:=stop_x_10) (stoph 39 469 [0x2a74e9c4a185685682938514e220a9d3ae9254e9c2a2f2558a53bff]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12157898859776573371
def wit : Circuit := ⟨[⟨.not,[1]⟩,⟨.or,[3,2]⟩,⟨.and,[4,2]⟩,⟨.or,[0,3]⟩,⟨.and,[7,4]⟩,⟨.or,[5,10]⟩,⟨.or,[6,9]⟩,⟨.and,[9,11]⟩,⟨.or,[8,1]⟩,⟨.not,[13]⟩,⟨.and,[0,5]⟩,⟨.and,[14,16]⟩,⟨.or,[17,15]⟩,⟨.and,[18,12]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127669__k14

theorem PEqualNP.Outside.V_meta_127669__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12157898859776573371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12157898859776573371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127669__k14.upper, PEqualNP.Outside.V_meta_127669__k14.lower⟩
