// Structural finite-field replay of the exact bond block determinant/derivative identity.
const P=1009;
const mod=x=>((x%P)+P)%P;
const pow=(x,n)=>{let y=1;while(n){if(n&1)y=mod(y*x);x=mod(x*x);n>>=1}return y};
const inv=x=>{x=mod(x);if(!x)throw Error('singular fixture');return pow(x,P-2)};
const mk=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>mod(f(i,j))));
const id=n=>mk(n,(i,j)=>+(i===j));
const mul=(A,B)=>mk(A.length,(i,j)=>A[i].reduce((s,a,k)=>s+a*B[k][j],0));
const plus=(A,B)=>mk(A.length,(i,j)=>A[i][j]+B[i][j]);
const neg=A=>mk(A.length,(i,j)=>-A[i][j]);
const tr=A=>mod(A.reduce((a,r,i)=>a+r[i],0));
function eliminate(A){
 const n=A.length,x=A.map((r,i)=>r.concat(id(n)[i]));let d=1;
 for(let j=0;j<n;j++){
  let k=j;while(k<n&&!x[k][j])k++;if(k===n)throw Error('singular fixture');
  if(k!==j){[x[k],x[j]]=[x[j],x[k]];d=mod(-d)}
  d=mod(d*x[j][j]);const q=inv(x[j][j]);x[j]=x[j].map(v=>mod(v*q));
  for(let i=0;i<n;i++)if(i!==j){const q=x[i][j];x[i]=x[i].map((v,k)=>mod(v-q*x[j][k]));}
 }
 return [d,x.map(r=>r.slice(n))];
}
let seed=414619,ok=0,used=0,skip=0;
function rr(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%P}
const check=(x,s)=>{if(!x)throw Error(s);ok++};
for(let z=0;z<1024;z++){
 const n=4+z%5,cut=2+z%(n-3),blk=(i,j)=>(i<cut)===(j<cut);
 const H=mk(n,()=>rr()),Hp=mk(n,()=>rr()),B=mk(n,(i,j)=>blk(i,j)?rr():0);
 const HB=mul(H,B),HpB=mul(Hp,B);
 const J=plus(id(n),mk(n,(i,j)=>blk(i,j)?HB[i][j]:0));
 const Jp=mk(n,(i,j)=>blk(i,j)?HpB[i][j]:0);
 const X=mk(n,(i,j)=>blk(i,j)?0:HB[i][j]),Xp=mk(n,(i,j)=>blk(i,j)?0:HpB[i][j]);
 let D,I,T,Jinv;try{[D,I]=eliminate(plus(id(n),HB));[T,Jinv]=eliminate(J)}catch(e){if(e.message==='singular fixture'){skip++;continue}throw e}
 const K=mul(Jinv,X),Kp=mul(Jinv,plus(Xp,neg(mul(Jp,K))));
 const [E,L]=eliminate(plus(id(n),K));used++;
 check(mod(T*E)===D,'determinant factorization');
 check(tr(K)===0&&tr(Kp)===0,'off-diagonal derivative trace');
 check(tr(mul(I,HpB))===mod(tr(mul(Jinv,Jp))+tr(mul(L,Kp))),'score decomposition');
 check(tr(mul(L,Kp))===mod(-tr(mul(mul(L,K),Kp))),'quadratic score after trace cancellation');
}
check(used>=1000,'too many singular samples');
console.log(ok+' exact structural checks, '+used+' nonsingular samples, '+skip+' singular skips');
