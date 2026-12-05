// Exact Kramers-pair residue and undivided two-source cancellation fixtures.
const P=1009, mod=x=>((x%P)+P)%P;
const mp=(a,b)=>mod(a*b),add=(a,b)=>mod(a+b),sub=(a,b)=>mod(a-b);
function inv(a){a=mod(a);if(!a)throw Error("zero denominator");let b=1;for(let k=P-2;k;k>>=1,a=mp(a,a))if(k&1)b=mp(b,a);return b;}
const ids=n=>Array.from({length:n},(_,i)=>i),mm=(n,m,f)=>ids(n).map(i=>ids(m).map(j=>mod(f(i,j))));
const sum=xs=>xs.reduce(add,0);
const mat=(A,B)=>mm(A.length,B[0].length,(i,j)=>sum(A[0].map((_,k)=>mp(A[i][k],B[k][j]))));
const tr=A=>mm(A[0].length,A.length,(i,j)=>A[j][i]);
const diag=v=>mm(v.length,v.length,(i,j)=>i===j?v[i]:0);
function det(A){if(!A.length)return 1;const B=A.map(v=>v.slice());let s=1;
 for(let j=0;j<B.length;j++){const i=B.findIndex((v,i)=>i>=j&&v[j]);if(i<0)return 0;if(i!==j){[B[i],B[j]]=[B[j],B[i]];s=mod(-s);}
 const p=B[j][j],u=inv(p);s=mp(s,p);for(let i=j+1;i<B.length;i++){const k=mp(B[i][j],u);for(let l=j+1;l<B.length;l++)B[i][l]=sub(B[i][l],mp(k,B[j][l]));}}
 return s;}
function pf(A,S=ids(A.length)){if(!S.length)return 1;const a=S[0];return sum(S.slice(1).map((b,k)=>mod((k%2?-1:1)*A[a][b]*pf(A,S.filter(x=>x!==a&&x!==b)))));}
const del=(A,...ii)=>A.filter((_,i)=>!ii.includes(i)).map(r=>r.filter((_,i)=>!ii.includes(i)));
let seed=12,checks=0;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%P;};
function ck(a,b){if(mod(a-b))throw Error("bad single-pair residue");checks++;}
for(let it=0;it<155;it++){
 const n=4,v=ids(n).map(rnd),u=sum(v.map(x=>mp(x,x)));if(!u)continue;
 const O=mm(n,n,(i,j)=>+(i===j)-mp(mp(2,v[i]),mp(v[j],inv(u))));
 const dd=[0,1+rnd()%(P-1),1+rnd()%(P-1),1+rnd()%(P-1)],c=dd.slice(1).reduce(mp,1),K=mm(n,n,(i,j)=>mp(O[i][0],O[j][0]));
 const X=it%n,Y=(X+1+it%(n-1))%n,signx=it%2?-1:1,signy=it%3?-1:1;
 const S0=mat(mat(O,diag(dd)),tr(O));
 const md=(S)=>mm(2*n,2*n,(i,j)=>S[i>>1][j>>1]*(i%2===j%2?0:i%2?-1:1));
 ck(pf(md(S0)),0);
 const px0=mod(signx*det(del(S0,X))),py0=mod(signy*det(del(S0,Y)));
 ck(px0,mod(c*signx*K[X][X]));ck(py0,mod(c*signy*K[Y][Y]));
 ck(mod(px0*py0*inv(c)),mod(c*signx*signy*mp(K[X][Y],K[X][Y])));
 for(const t of [1,2,7]){
   const S=mm(n,n,(i,j)=>S0[i][j]+mp(t,K[i][j])), R=mat(mat(O,diag([inv(t),...dd.slice(1).map(inv)])),tr(O));
   const p=pf(md(S)),px=mod(signx*det(del(S,X))),py=mod(signy*det(del(S,Y))),pxy=mod(signx*signy*det(del(S,X,Y)));
   ck(p,mp(c,t));ck(px,mod(signx*mp(p,R[X][X])));ck(py,mod(signy*mp(p,R[Y][Y])));
   ck(pxy,sub(mp(px,mp(py,inv(p))),mod(signx*signy*mp(p,mp(R[X][Y],R[Y][X])))));
 }
}
console.log({exactChecks:checks,prime:P});
