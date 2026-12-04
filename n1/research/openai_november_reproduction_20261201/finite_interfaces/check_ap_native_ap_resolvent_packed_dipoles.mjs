import assert from 'node:assert/strict';
const p=1009;
const mod=x=>(x%p+p)%p;
const pow=(x,n)=>{let y=1;while(n){if(n&1)y=mod(y*x);x=mod(x*x);n>>=1;}return y;};
const inv=x=>{assert.notEqual(mod(x),0);return pow(mod(x),p-2);};
const arr=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>mod(f(i,j))));
const I=n=>arr(n,n,(i,j)=>+(i===j));
const add=(a,b,s=1)=>arr(a.length,a[0].length,(i,j)=>a[i][j]+s*b[i][j]);
const mul=(a,b)=>arr(a.length,b[0].length,(i,j)=>a[i].reduce((v,x,k)=>mod(v+x*b[k][j]),0));
const tr=a=>arr(a[0].length,a.length,(i,j)=>a[j][i]);
const block=(a,s,t,d=3)=>arr(d,d,(i,j)=>a[s*d+i][t*d+j]);
const plus=(a,b)=>add(a,b);
const neg=a=>arr(a.length,a[0].length,(i,j)=>-a[i][j]);
function elim(a){
 const n=a.length,z=a.map((row,i)=>[...row,...I(n)[i]]);
 let det=1;
 for(let j=0;j<n;j++){let k=j;while(k<n&&!z[k][j])++k;if(k===n)return [0,null];
 if(k!==j){[z[k],z[j]]=[z[j],z[k]];det=mod(-det);}
 const q=z[j][j],r=inv(q);det=mod(det*q);
 for(let c=j;c<2*n;c++)z[j][c]=mod(z[j][c]*r);
 for(let i=0;i<n;i++)if(i!==j&&z[i][j]){const f=z[i][j];for(let c=j;c<2*n;c++)z[i][c]=mod(z[i][c]-f*z[j][c]);}
 }return [det,z.map(row=>row.slice(n))];
}
const rot=(x,a,b)=>{const d=inv(1+x*x),c=mod((1-x*x)*d),s=mod(2*x*d), z=I(3);z[a][a]=z[b][b]=c;z[a][b]=mod(-s);z[b][a]=s;return z;};
const shift=S=>arr(3*S.length,3*S.length,(i,j)=>{
 const t=(j/3)|0,u=(i/3)|0;
 return u===(t+1)%S.length?(t===S.length-1?-1:1)*S[t][i%3][j%3]:0;
});
const path=(S,s,l)=>{let q=I(3);for(let i=0;i<l;i++)q=mul(S[(s+i)%S.length],q);return q;};
let cases=0, checks=0;
const check=(a,b)=>{assert.deepEqual(a,b);checks++;};
for(let n=7;n<=11;n++)for(let seed=1;seed<=40;seed++){
 const slots=[0,2,n-1],receivers=slots.map(x=>(x+1)%n);
 const F=rot(1+seed,0,1),free=Array.from({length:n},(_,i)=>path([F],0,1+(i+seed)%3)), S=free.slice(), R=slots.map((_,j)=>rot(seed+3+j,j,(j+1)%3));
 for(let j=0;j<slots.length;j++) S[slots[j]]=mul(R[j],free[slots[j]]);
 const Q0=shift(free),Q=shift(S),D0=add(I(3*n),Q0,-1),D=add(I(3*n),Q,-1), [d0,G]=elim(D0),[d,g]=elim(D);
 if(!d0||!d)continue;
 cases++;
 const V=arr(3*n,9,(i,j)=>((i/3)|0)===receivers[(j/3)|0]? +(i%3===j%3):0);
 const W=arr(9,3*n,(i,j)=>receivers[(i/3)|0]===((j/3)|0)? add(R[(i/3)|0],I(3),-1)[i%3][j%3]:0);
 check(add(D0,mul(mul(V,W),Q0),-1),D);
 const K=mul(mul(mul(W,Q0),G),V),L=add(I(9),K,-1),[dl,l]=elim(L);
 check(mod(dl*d0),d);
 check(plus(G,mul(mul(mul(mul(mul(G,V),l),W),Q0),G)),g);
 for(let s=0;s<n;s++){
  const M=path(S,s,n),[dm,m]=elim(plus(I(3),M));
  check(mul(M,tr(M)),I(3));check(dm,d);
  check(m,block(g,s,s));
  for(let t=s+1;t<n;t++)check(mul(path(S,s,t-s),m),block(g,t,s));
 }
 for(let j=0;j<3;j++){
 const U=free.slice();U[slots[j]]=S[slots[j]];
 const [single]=elim(add(I(3*n),shift(U),-1));
 const [local]=elim(add(I(3),block(K,j,j),-1));
 check(mod(d0*local),single);
 }
}
const dist=(n,x,y)=>Math.min(Math.abs(x-y),n-Math.abs(x-y));
let paths=0;
for(let N of [24,32,40,56])for(let gap of [2,3,4,5]){
 const v=[];for(let i=gap;i<N-gap;i+=gap)if(dist(N,N/2,i)>=gap&&i!==N/2)v.push(i);
 const go=(cur,d,path)=>{
 if(d===0){
 const xs=[0,...path,N/2],ds=xs.slice(1).map((x,i)=>dist(N,x,xs[i]));
 const l=ds.indexOf(Math.max(...ds)); assert(ds[l]*ds.length>=N/2);checks++;
 const e=ds.map((_,i)=>i===0||i===ds.length-1?4:3).filter((_,i)=>i!==l);
 check(e.filter(x=>x===4).length,l===0||l===ds.length-1?1:2);
 check(e.length,path.length);paths++;
 return;
 }
 for(const j of v)if(j!==cur)go(j,d-1,[...path,j]);
 };
 for(let r=1;r<=3;r++)go(0,r,[]);
}
console.log(JSON.stringify({cases,paths,checks}));
