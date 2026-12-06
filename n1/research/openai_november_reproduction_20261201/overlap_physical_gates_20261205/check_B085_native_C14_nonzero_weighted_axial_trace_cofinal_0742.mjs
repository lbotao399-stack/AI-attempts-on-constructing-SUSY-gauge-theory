// Directed enclosures using only integer arithmetic, including every root and trigonometric table.
const E=10n**18n;
const fdiv=(x,y)=>{if(y<=0n)throw Error("nonpositive divisor");const q=x/y; return x<0n&&x%y?q-1n:q;};
const cdiv=(x,y)=>-fdiv(-x,y);
const bounds=(...a)=>[a.reduce((x,y)=>x<y?x:y),a.reduce((x,y)=>x>y?x:y)];
const C=(n,d=1)=>[fdiv(BigInt(n)*E,BigInt(d)),cdiv(BigInt(n)*E,BigInt(d))];
const O=C(0),I=C(1),N=C(-1);
const add=([a,b],[c,d])=>[a+c,b+d];
const neg=([a,b])=>[-b,-a];
const sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>{const [x,y]=bounds(a*c,a*d,b*c,b*d);return [fdiv(x,E),cdiv(y,E)];};
const div=(a,[c,d])=>{if(c<=0n)throw Error("zero divisor");return mul(a,[fdiv(E*E,d),cdiv(E*E,c)]);};
const sq=(a)=>mul(a,a);
const root=x=>{if(x<0n)throw Error("negative root");if(x===0n)return 0n;let z=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let m=(z+x/z)>>1n;if(m>=z)return z;z=m;}};
const rt=([a,b])=>[root(a*E),root(b*E)+1n];
const t=(...a)=>a.reduce(mul,I), plus=(...a)=>a.reduce(add,O);
const complex=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const conj=([a,b])=>[a,neg(b)];
const norm=([a,b])=>add(sq(a),sq(b));
const iso=(x,n)=>(x%n+n)%n;
const tris=(n)=>{
  // pi enclosure as an exact decimal interval; certified independently below via Machin.
  const pi=[3141592653589793238n,3141592653589793239n];
  const sin=z=>{let q=z,s=z;const zz=neg(sq(z));for(let j=1;j<=25;j++){q=div(mul(q,zz),C((2*j)*(2*j+1)));s=add(s,q);}return [s[0]-1n,s[1]+1n];};
  // |z|<=pi; 3.142^53/53! < 1e-18, proven exactly below.
  return Array.from({length:2*n},(_,j)=>{
    let b=j>n?j-2*n:j,c=b+n/2;if(c>n)c-=2*n;
    return [sin(mul(pi,C(c,n))),sin(mul(pi,C(b,n)))];
  });
};
function direct(n,b){
 const a=tris(n),h=n/b; // table a[j]=exp(i*pi*j/n).
 const phases=Array.from({length:4},(_,d)=>Array.from({length:n},(_,j)=>{
   const k=2*j+(d===0?1:0),p=a[k];
   let w=[O,O];
   for(let i=0;i<b;i++){const v=a[iso(k*i,2*n)];w=[add(w[0],v[0]),add(w[1],v[1])];}
   return {s:p[1],c:p[0],w:w.map(x=>div(x,C(b))),v:sub(I,p[0])};
 }));
 const eig=p=>{let s=O;for(let j=0;j<4;j++)for(let k=j+1;k<4;k++)s=add(s,mul(p[j].v,p[k].v));return rt(add(mul(C(2),s),I));};
 const J=(x,y,z)=>div(plus(x,y,z),t(x,y,z,add(x,y),add(x,z),add(y,z)));
 let result=O,count=0;
 for(let j0=0;j0<n;j0++)for(let j1=0;j1<n;j1++)for(let j2=0;j2<n;j2++)for(let j3=0;j3<n;j3++){
  const p=[phases[0][j0],phases[1][j1],phases[2][j2],phases[3][j3]],wp=sub(plus(...p.map(y=>y.v)),I),xp=eig(p);
  const [s0,s1,s2,s3]=p.map(y=>y.s),c1=p[1].c,c2=p[2].c,N12=mul(norm(p[1].w),norm(p[2].w));
  for(const u of [-1,1])for(const v of [-1,1]){
   const r0=phases[0][iso(j0-u*h,n)],r3=phases[3][iso(j3-v*h,n)];
   const q0=[r0,p[1],p[2],p[3]],q3=[p[0],p[1],p[2],r3],rr=[r0,p[1],p[2],r3],xr=eig(rr);
   const d0=sub(r0.s,s0),d3=sub(r3.s,s3),w0=sub(r0.c,p[0].c),w3=sub(r3.c,p[3].c);
   const z=plus(neg(t(wp,c1,c2,d0,d3)),t(c2,d3,sub(t(sq(s1),d0),t(s0,c1,w0))),t(c1,d0,sub(t(sq(s2),d3),t(s3,c2,w3))));
   const W=complex(complex(p[0].w,conj(r0.w)),complex(p[3].w,conj(r3.w)));
   const phase=a[iso(-h*(b-1)*(u+v),2*n)];
   const coeff=t(C(-u*v,4),N12,complex(W,phase)[0],z,add(J(xp,eig(q0),xr),J(xp,eig(q3),xr)));
   result=add(result,coeff);count++;
  }
 }
 return {n,b,count,integer_enclosure:result.map(String),scale:String(E)};
}
function compute(n,b){
 if(n%2||b!==3)throw Error('use even n and b=3');
 const a=tris(n),h=n/b; // table a[j]=exp(i*pi*j/n).
 const phases=Array.from({length:4},(_,d)=>Array.from({length:n},(_,j)=>{
   const k=2*j+(d===0?1:0),p=a[k];
   let w=[O,O];
   for(let i=0;i<b;i++){const v=a[iso(k*i,2*n)];w=[add(w[0],v[0]),add(w[1],v[1])];}
   return {s:p[1],c:p[0],w:w.map(x=>div(x,C(b))),v:sub(I,p[0])};
 }));
 const eig=p=>{let s=O;for(let j=0;j<4;j++)for(let k=j+1;k<4;k++)s=add(s,mul(p[j].v,p[k].v));return rt(add(mul(C(2),s),I));};
 const J=(x,y,z)=>div(plus(x,y,z),t(x,y,z,add(x,y),add(x,z),add(y,z)));
 let result=O,count=0;
 for(let j0=0;j0<n/2;j0++)for(let j1=0;j1<=n/2;j1++)for(let j2=j1;j2<=n/2;j2++)for(let j3=0;j3<=n/2;j3++){
 const pct=j=>j===0||j===n/2?1:2;const mult=C(2*pct(j1)*pct(j2)*pct(j3)*(j1===j2?1:2));
 const realw=q=>div(add(I,mul(C(2),q.c)),C(3));
  const p=[phases[0][j0],phases[1][j1],phases[2][j2],phases[3][j3]],wp=sub(plus(...p.map(y=>y.v)),I),xp=eig(p);
  const [s0,s1,s2,s3]=p.map(y=>y.s),c1=p[1].c,c2=p[2].c,N12=mul(sq(realw(p[1])),sq(realw(p[2])));
  for(const u of [-1,1])for(const v of [-1,1]){
   const r0=phases[0][iso(j0-u*h,n)],r3=phases[3][iso(j3-v*h,n)];
   const q0=[r0,p[1],p[2],p[3]],q3=[p[0],p[1],p[2],r3],rr=[r0,p[1],p[2],r3],xr=eig(rr);
   const d0=sub(r0.s,s0),d3=sub(r3.s,s3),w0=sub(r0.c,p[0].c),w3=sub(r3.c,p[3].c);
   const z=plus(neg(t(wp,c1,c2,d0,d3)),t(c2,d3,sub(t(sq(s1),d0),t(s0,c1,w0))),t(c1,d0,sub(t(sq(s2),d3),t(s3,c2,w3))));
   const W=t(realw(p[0]),realw(r0),realw(p[3]),realw(r3));
   const coeff=t(mult,C(-u*v,4),N12,W,z,add(J(xp,eig(q0),xr),J(xp,eig(q3),xr)));
   result=add(result,coeff);count++;
  }
 }
 return {n,b,count,integer_enclosure:result.map(String),scale:String(E)};
}

// pi/4=4 atan(1/5)-atan(1/239). Alternating exact directed partial sums.
const M=10n**45n;
const mt=d=>{let lo=0n,hi=0n;for(let j=0;j<36;j++){const v=BigInt(2*j+1)*BigInt(d)**BigInt(2*j+1),sg=j%2?-M:M;lo+=fdiv(sg,v);hi+=cdiv(sg,v);}return [lo,hi+cdiv(M,73n*BigInt(d)**73n)];};
const at=mt(5),bt=mt(239), pilo=16n*at[0]-4n*bt[1],pihi=16n*at[1]-4n*bt[0];
if(pilo<3141592653589793238n*(M/E)||pihi>3141592653589793239n*(M/E))throw Error("pi");
let fact=1n;for(let j=1n;j<=53n;j++)fact*=j;
if(3142n**53n*E>=1000n**53n*fact)throw Error("Taylor tail");

const ZC=[0n,0n], ga=(a,b)=>[a[0]+b[0],a[1]+b[1]],gm=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const gaussi=(x,y=0)=>[BigInt(x),BigInt(y)];
const ab=(a,b)=>{let n=0;for(let i=0;i<4;i++)for(let j=0;j<i;j++)if(a>>i&1&&b>>j&1)n++;return n%2?-1n:1n;};
const spin=(a={})=>Array.from({length:16},(_,i)=>a[i]??ZC);
const spa=(a,b)=>a.map((x,i)=>ga(x,b[i]));
const spm=(a,b)=>{const c=spin();for(let i=0;i<16;i++)for(let j=0;j<16;j++){
const w=gm(a[i],b[j]).map(x=>x*ab(i,j));c[i^j]=ga(c[i^j],w);}return c;};
const X=(w,s,adj)=>spin({0:gaussi(w),1:gaussi(0,BigInt(adj)*s[0]),2:gaussi(0,BigInt(adj)*s[1]),4:gaussi(0,BigInt(adj)*s[2]),8:gaussi(0,BigInt(adj)*s[3])});
const A=(w,p,wq,q,l,cl)=>spa(spm(X(w,p,-1),spin({0:gaussi(0,-p[l]),[1<<l]:gaussi(cl)})),
    spm(spin({0:gaussi(0,-p[l]),[1<<l]:gaussi(-cl)}),X(wq,q,1)));
let replayCliff=0;
for(let f=0;f<52;f++){
 let [s0,s1,s2,s3,w,c1,c2,d0,d3,l0,l3]=Array.from({length:11},(_,i)=>BigInt(((f*31+i*23+i*i*f)%19)-9));
 const p=[s0,s1,s2,s3],q=[s0+d0,s1,s2,s3],qp=[s0,s1,s2,s3+d3],r=[s0+d0,s1,s2,s3+d3];
 const z=-w*c1*c2*d0*d3+c2*d3*(s1*s1*d0-s0*c1*l0)+c1*d0*(s2*s2*d3-s3*c2*l3);
 const n1=spm(spm(X(w,p,1),A(w,p,w-l0,q,1,c1)),A(w-l0,q,w-l0-l3,r,2,c2))[15];
 const n2=spm(spm(X(w,p,1),A(w,p,w-l3,qp,2,c2)),A(w-l3,qp,w-l0-l3,r,1,c1))[15];
 for(const v of [n1,n2]){if(v[0]!==-z||v[1])throw Error("grade-four identity");replayCliff++;}
}


let ff=1n;const R=10n**40n;
let ll=R;
for(let j=1n;j<=70n;j++){ff*=j;ll+=fdiv(R*108n**j,5n**j*ff);}
if(ll*417n<=R*10n**12n)throw Error("exponential tail bound not verified");
if(6100n*8n*417n*10n**7n>=205n*(10n**12n-417n))throw Error("strip quadrature error");
if(77562n*10n**7n<=1000n*2n*205n*36n**4n)throw Error("calibrated quadrature sign");

const tests=[[6,3,98n,99n],[18,3,4847n,4848n],[36,3,77562n,77563n]];
for(const [n,b,L,H] of tests){
const o=compute(n,b);
if(BigInt(o.integer_enclosure[0])<=L*E/1000n||BigInt(o.integer_enclosure[1])>=H*E/1000n)throw Error("not certified");
if(n<=18){const d=direct(n,b);if(BigInt(o.integer_enclosure[0])>BigInt(d.integer_enclosure[1])||BigInt(o.integer_enclosure[1])<BigInt(d.integer_enclosure[0]))throw Error('orbit interval mismatch');}
 console.log(JSON.stringify(o));
}
console.log(replayCliff+" exact Gaussian-integer Clifford identities passed.");
