// Modular checks of resolvent commutators and separated block extraction; not physical spectra.
const p=101,m=x=>(x%p+p)%p;let n=0;
const assert=x=>{if(!x)throw Error("check "+n);n++};
const N=5,I=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>+(i===j)));
const add=(a,b,k=1)=>a.map((r,i)=>r.map((v,j)=>m(v+k*b[i][j])));
const mul=(a,b)=>a.map(r=>r.map((_,j)=>m(r.reduce((s,x,i)=>s+x*b[i][j],0))));
const c=(a,b)=>add(mul(a,b),mul(b,a),-1);
function inv(a){const z=a.map((r,i)=>r.concat(I[i]));for(let j=0;j<N;j++){let k=z.findIndex((r,i)=>i>=j&&r[j]!==0);if(k<0)return null;[z[j],z[k]]=[z[k],z[j]];let d=1;while(m(d*z[j][j])!==1)d++;z[j]=z[j].map(x=>m(d*x));for(let i=0;i<N;i++)if(i!==j){const v=z[i][j];z[i]=z[i].map((x,l)=>m(x-v*z[j][l]))}}return z.map(r=>r.slice(N));}
const v=I.map((r,i)=>r.map(x=>x*[0,0,50,1,1][i]));
for(let k=0;k<512;k++){
 let h=I.map((r,i)=>r.map((_,j)=>m((i+j+k+1)**3+(i*j+k)**2*(k+7)+(i===j?k:0))));
 const r=inv(add(h,I,10));if(!r)continue;
 const j=c(v,h),left=c(v,c(v,r)), rj=mul(r,j);
 const right=add(add(mul(mul(rj,rj),r),mul(mul(rj,rj),r)),mul(mul(r,c(v,j)),r),-1);
 for(let a=0;a<N;a++)for(let b=0;b<N;b++)assert(left[a][b]===right[a][b]);
 for(let a of [0,1])for(let b of [3,4])assert(left[a][b]===r[a][b]&&left[b][a]===r[b][a]);
}
for(let x=1;x<p;x++)for(let y=1;y<p;y++){
 const d=m(x*x+y*y);if(!d)continue;
 const get=t=>{let j=1;while(m(t*j)!==1)j++;return j};
 assert(m(get(x)-x*get(d))===m(y*y*get(m(x*d))));
}
console.log(n+" exact checks");
