"use strict";
const ck=(p,m)=>{if(!p)throw Error(m)};
const P=65537n,mod=x=>(x%P+P)%P;
const iv=x=>{let b=mod(x),y=1n;ck(b!==0n,"zero inverse");for(let e=P-2n;e;e>>=1n,b=mod(b*b))if(e&1n)y=mod(y*b);return y};
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,v,k)=>s+v*B[k][j],0n))));
const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>mod(v+B[i][j])));
const neg=A=>A.map(r=>r.map(v=>mod(-v)));
function gi(A){let n=A.length,M=A.map((r,i)=>[...r,...I(n)[i]]),d=1n;for(let j=0;j<n;j++){let k=j;while(k<n&&M[k][j]===0n)k++;if(k===n)return {d:0n};if(k!==j){[M[j],M[k]]=[M[k],M[j]];d=mod(-d)}let t=M[j][j];d=mod(d*t);M[j]=M[j].map(v=>mod(v*iv(t)));for(let i=0;i<n;i++)if(i!==j){let f=M[i][j];M[i]=M[i].map((v,l)=>mod(v-f*M[j][l]))}}return{d,g:M.map(r=>r.slice(n))}}
const sub=(A,i,j,n)=>A.slice(i,i+n).map(r=>r.slice(j,j+n));
const pad=(A,off,n)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i>=off&&j>=off&&i<off+A.length&&j<off+A.length?A[i-off][j-off]:0n));
const same=(A,B)=>JSON.stringify(A.map(r=>r.map(String)))===JSON.stringify(B.map(r=>r.map(String)));
let schur=0,reset=0,prob=0,near=0;
for(let s=1;s<=43;s++)for(let e=1;e<=9;e++){
 const K=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>mod(BigInt((i===j?11+s:0)+(i+2)*(j+1)*s+i*i+j*j+e*i*j))));
 const EA=[[BigInt(e),1n],[BigInt(s),BigInt(2*e+1)]],EB=[[BigInt(s+e),BigInt(e)],[2n,BigInt(s+3)]];
 const A=pad(EA,0,4),B=pad(EB,2,4),k0=gi(K),kA=gi(add(K,A)),kB=gi(add(K,B)),kAB=gi(add(add(K,A),B));
 if([k0,kA,kB,kAB].some(k=>k.d===0n))continue;
 const G=k0.g,MA=add(I(2),mul(sub(G,0,0,2),EA)),MB=add(I(2),mul(sub(G,2,2,2),EB));
 const ia=gi(MA),ib=gi(MB);ck(ia.d!==0n&&ib.d!==0n,"diagonal reset invertible");
 ck(same(ia.g,add(I(2),neg(mul(sub(kA.g,0,0,2),EA)))),"reset inverse A");
 ck(same(ib.g,add(I(2),neg(mul(sub(kB.g,2,2,2),EB)))),"reset inverse B");reset+=2;
 const X=mul(mul(mul(mul(mul(ib.g,sub(G,2,0,2)),EA),ia.g),sub(G,0,2,2)),EB);
 ck(mod(kAB.d*k0.d)===mod(kA.d*kB.d*gi(add(I(2),neg(X))).d),"Schur determinant ratio");
 schur++;
}
const abs=x=>x<0n?-x:x;
for(let a=1n;a<=4n;a++)for(let b=1n;b<=4n;b++)for(let c=1n;c<=4n;c++)for(let d=1n;d<=4n;d++)
for(let mask=0;mask<16;mask++){
 let aR=[a,b],bR=[c,d],r=[],w=[],lo=4n,hi=5n;
 for(let i=0;i<2;i++)for(let j=0;j<2;j++){let t=aR[i]*bR[j],m=(mask>>(2*i+j)&1)?hi:lo;r.push(t);w.push(t*m);}
 let R=r.reduce((s,v)=>s+v,0n),W=w.reduce((s,v)=>s+v,0n);
 for(let k=0;k<4;k++){ck(w[k]*R*hi>=r[k]*W*lo,"normalized lower");ck(w[k]*R*lo<=r[k]*W*hi,"normalized upper");}
 let f=[-2n,1n],g=[2n,-1n],ef=0n,eg=0n,efg=0n;
 for(let i=0;i<2;i++)for(let j=0;j<2;j++){let z=w[2*i+j];ef+=z*f[i];eg+=z*g[j];efg+=z*f[i]*g[j];}
 ck(abs(efg*W-ef*eg)*lo<=3n*4n*(hi-lo)*W*W,"conditional covariance budget");prob++;
}
for(const N of [4,6,8])for(let r=0;r<=N/2;r++){
 let lifts=k=>k===N/2?[k,-k]:[k>N/2?k-N:k];
 let M=Array.from({length:4},()=>Array(4).fill(0n));
 for(let a=0;a<N;a++)for(let b=0;b<N;b++)for(let c=0;c<N;c++)for(let d=0;d<N;d++){
  let L=[a,b,c,d].map(lifts),q0=L.map(z=>z[0]);if(Math.max(...q0.map(Math.abs))>r)continue;
  let w=BigInt((1+q0.reduce((s,z)=>s+z*z,0))*16/L.reduce((s,z)=>s*z.length,1));
  for(let i of L[0])for(let j of L[1])for(let k of L[2])for(let l of L[3]){
   let q=[i,j,k,l];for(let u=0;u<4;u++)for(let v=0;v<4;v++)M[u][v]+=w*BigInt(q[u]*q[v]);
  }
 }
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)ck(M[i][j]===(i===j?M[0][0]:0n),"near isotropic moment");
 near++;
}
console.log("PASS Schur="+schur+" reset="+reset+" conditional="+prob+" near="+near+" total="+(schur+reset+prob+near));
