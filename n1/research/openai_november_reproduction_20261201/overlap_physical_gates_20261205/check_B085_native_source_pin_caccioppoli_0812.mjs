// Exact modular true AP shift path, graph energy, and product commutator checks.
const p=1009, mod=x=>((x%p)+p)%p;
const pw=(a,b)=>b===0?1:mod(pw(mod(a*a),b>>1)*(b&1?a:1));
const inv=a=>{if(!mod(a))throw Error("zero");return pw(mod(a),p-2);};
const I=[[1,0,0],[0,1,0],[0,0,1]],M=(f)=>I.map((r,i)=>r.map((_,j)=>mod(f(i,j))));
const O=M(()=>0), add=(a,b)=>M((i,j)=>a[i][j]+b[i][j]), sub=(a,b)=>M((i,j)=>a[i][j]-b[i][j]),
  mul=(a,b)=>M((i,j)=>a[i].reduce((z,x,k)=>z+x*b[k][j],0)), T=a=>M((i,j)=>a[j][i]), sc=(a,t)=>M((i,j)=>t*a[i][j]);
const dot=(v,w)=>mod(v.reduce((s,u,j)=>s+u*w[j],0)), apply=(a,w)=>a.map(r=>dot(r,w));
const vsub=(a,b)=>a.map((v,j)=>mod(v-b[j]));
const N=4,V=N**4;let count=0;
const check=b=>{if(!b)throw Error("finite identity");count++;};
const eq=(a,b)=>a.forEach((r,i)=>r.forEach((x,j)=>check(x===b[i][j])));
function mt(x,i,d){
 const z=(x>>>(2*i))&3;
 return [x+( ((z+d+N)%N)-z)*(1<<(2*i)), i===0&&(z+d<0||z+d>=N)?-1:1];
}
const rot=(q)=>{
 let [a,b,c,d]=q,k=mod(a*a+b*b+c*c+d*d);
 if(k===0)return I;
 return sc([[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],[2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],[2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d]],inv(k));
};
for(let f=1;f<=8;f++){
 const U=Array.from({length:V},(_,x)=>I.concat([0]).map((_,i)=>rot(Array.from({length:4},(_,j)=>1+(7*f+19*x+31*i+13*j+j*x*f+i*i*j)%97))));
 function edge(x,i,d){
   const [y,ph]=mt(x,i,d);
   return [y,d>0?U[x][i]:T(U[y][i]),ph];
 }
 const w=Array.from({length:V},(_,x)=>[mod(17*x*f+5), mod(x*x+f),mod(3*x*f*f+49)]);
 let ks=0,ls=0;
 for(let x=0;x<V;x++)for(let i=0;i<4;i++){
   const [y,a,ap]=edge(x,i,1),[z,b,bp]=edge(x,i,-1);
   const v=apply(sc(a,ap),w[y]),v2=apply(sc(b,bp),w[z]),vw=vsub(w[x],v);
   ks=mod(ks+dot(vw,vw));ls=mod(ls+dot(w[x],w[x].map((c,j)=>mod(2*c-v[j]-v2[j]))));
   for(let j=i+1;j<4;j++)for(const d of [-1,1])for(const e of [-1,1]){
     const [y0,u,up]=edge(x,i,d),[y1,v,vp]=edge(y0,j,e),[z0,r,rp]=edge(x,j,e),[z1,s,sp]=edge(z0,i,d);
     check(y1===z1&&up*vp===rp*sp);
     const av=mul(u,v),bs=mul(r,s);
     eq(sub(av,bs),mul(sub(mul(av,T(bs)),I),bs));
     eq(sc(sub(av,bs),up*vp),sub(sc(av,up*vp),sc(bs,rp*sp)));
   }
 }
 check(ks===ls);
}
for(let n=0;n<180;n++){
 const F=M((i,j)=>n+7*i+31*j+i*j*n),A=M((i,j)=>n+n*i+19*j*j+3*i*j),
 B=M((i,j)=>11*n+5*i*i+3*j+2*i*j+n*j);
 const C=(a,b)=>sub(mul(a,b),mul(b,a));
 eq(C(F,mul(A,B)),add(mul(C(F,A),B),mul(A,C(F,B))));
}
console.log(`${count} exact AP holonomy, kinetic graph and contact-product checks passed.`);
