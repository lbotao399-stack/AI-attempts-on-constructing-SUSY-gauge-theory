const p=65537,m=x=>((x%p)+p)%p;
const mat=f=>Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>m(f(i,j))));
const tr=A=>mat((i,j)=>A[j][i]),mul=(A,B)=>mat((i,j)=>A[i].reduce((s,x,k)=>s+x*B[k][j],0));
const pf=A=>m(A[0][1]*A[2][3]-A[0][2]*A[1][3]+A[0][3]*A[1][2]);
let n=0; function ok(s){if(!s)throw Error("test "+n);n++;}
for(let a=1;a<=40;a++)for(let b=1;b<=41;b++){
 const G=mat((i,j)=>i===j?1:i===2&&j===0?a:i===3&&j===1?b:0),Gi=mat((i,j)=>i===j?1:i===2&&j===0?-a:i===3&&j===1?-b:0);
 for(let e=0;e<83;e++){
  const can=(x,y)=>mat((i,j)=>i===0&&j===1?x:i===1&&j===0?-x:i===2&&j===3?y:i===3&&j===2?-y:0);
  const A=mul(mul(tr(Gi),can(e,1)),Gi),N=mul(mul(G,can(-1,-e)),tr(G)),AN=mul(A,N);
  ok(pf(A)===e&&pf(N)===e);
  ok(AN.every((r,i)=>r.every((v,j)=>v===(i===j?e:0))));
  if(e===0)ok(m(N[0][1]*N[2][3])!==0&&pf(N)===0);
 }
}
return n;