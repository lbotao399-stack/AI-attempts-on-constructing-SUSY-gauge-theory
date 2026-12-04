import assert from 'node:assert/strict';
let checks=0;
const ok=(a)=>{assert(a);checks++;};
const add=(a,b)=>a.map((x,i)=>x+b[i]),zero=()=>[0,0,0,0];
const ax=x=>Math.abs(x)-1;
const step=x=>zero().map((_,i)=>ax(x)===i?Math.sign(x):0);
const disp=w=>w.reduce((s,x)=>add(s,step(x)),zero());
const cmp=v=>v.flatMap((n,i)=>Array(Math.abs(n)).fill((i+1)*Math.sign(n)));
const nrm=v=>v.reduce((s,x)=>s+Math.abs(x),0);
const same=(a,b)=>a.every((x,i)=>x===b[i])&&a.length===b.length;
const mod=(x,n)=>((x%n)+n)%n;
const chars=[...Array(8)].map((_,k)=>k<4?k+1:3-k);
function swapSort(a,b){
 let w=[...cmp(a),...cmp(b)],count=0;
 for(let k=1;k<w.length;k++)for(let j=k;j&&ax(w[j-1])>ax(w[j]);j--){
   // Paths before and after the interchange form one oriented plaquette.
   const x=w[j-1],y=w[j],p=disp(w.slice(0,j-1));
   const u=add(p,step(x)), v=add(p,step(y)),z=add(u,step(y));
   ok(new Set([p,u,v,z].map(q=>q.join(','))).size===4);
   ok(same(z,add(v,step(x))));
   const loop=[x,y,-x,-y];
   ok(same(disp(loop),zero()));
   const seam=(path,start,n)=>{
     let h=start,k=0;
     for(const s of path)if(ax(s)===3){const nh=h+Math.sign(s);k+=Math.floor(nh/n)-Math.floor(h/n);h=nh;}
     return mod(k,2);
   };
   for(const n of [4,5]) ok(seam(loop,p[3],n)===0);
   w[j-1]=y;w[j]=x;count++;
 }
 const sorted=w.reduce((s,x)=>{if(s.at(-1)===-x)s.pop();else s.push(x);return s;},[]);
 ok(same(sorted,cmp(add(a,b))));
 ok(count===a.reduce((s,ai,i)=>s+Math.abs(ai)*b.slice(0,i).reduce((r,bj)=>r+Math.abs(bj),0),0));
 return count;
}
function fill(w){
 if(w.length<2)return[disp(w),0];
 const k=w.length>>1,[a,A]=fill(w.slice(0,k)),[b,B]=fill(w.slice(k));
 return[add(a,b),A+B+swapSort(a,b)];
}
function signature(w){
 let q=zero(),area=Array(6).fill(0);
 for(const s of w){
   const e=step(s);let d=0;
   for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)area[d++]+=q[i]*e[j]-q[j]*e[i];
   q=add(q,e);
 }
 return area;
}
let gen=9091;
function rnd(){gen=(Math.imul(gen,1664525)+1013904223)>>>0;return gen;}
for(let trial=0;trial<220;trial++){
 const m=2+(rnd()%20);
 const w=Array.from({length:m},()=>rnd()%5===0?0:chars[(rnd()>>>12)%8]);
 if(trial%2===0)w.push(...disp(w).flatMap((n,i)=>Array(Math.abs(n)).fill(-(i+1)*Math.sign(n))));
 const v=disp(w),nv=2**Math.ceil(Math.log2(w.length)),[x,A]=fill([...w,...Array(nv-w.length).fill(0)]);
 ok(same(v,x));
 const s=signature([...w,...cmp(v).reverse().map(a=>-a)]);
 ok(s.reduce((x,y)=>x+Math.abs(y),0)<=2*A);
}
for(let k=0;k<=1024;k++){
 const z=Array.from({length:4},(_,j)=>(k>>j)&7);
 ok(nrm(z)**2<=4*z.reduce((a,b)=>a+b*b,0));
}

// Exhaustive two-axis lazy bridges, counting all individual oriented moves.
for(let m=1;m<=7;m++){
 const N=2**Math.ceil(Math.log2(m));
 let bridges=0,square=0;
 function visit(w,q){
   if(w.length===m){
     if(nrm(q))return;
     const [,a]=fill([...w,...Array(N-m).fill(0)]);
     bridges++; square+=a*a; return;
   }
   for(const x of [0,1,-1,2,-2])visit([...w,x],add(q,step(x)));
 }
 visit([],zero());
 let count=0;
 for(let i=0;2*i<=m;i++)for(let j=0;2*(i+j)<=m;j++){
   const fact=n=>n===0?1:n*fact(n-1);
   count+=fact(m)/(fact(i)**2*fact(j)**2*fact(m-2*i-2*j));
 }
 ok(bridges===count);
 ok(square<=bridges*m*m*Math.ceil(Math.log2(2+m))**2);
}
console.log({exactChecks:checks});

