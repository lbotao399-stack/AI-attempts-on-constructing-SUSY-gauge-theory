// Exact lattice packing and original product-law variance algebra.
let nchecks=0;
const check=(x,m)=>{if(!x)throw Error(m);++nchecks;};
for(const [A,B,C,T] of [[4,4,4,4],[5,5,7,5],[5,6,5,7],[7,8,9,10],[36,36,36,36],[36,36,36,38]]){
 const cyc=(x,n)=>x%n, good=(n,k)=>k%2===0&&k<2*Math.floor(n/2);
 const pair=(x,y,z,t)=>good(B,y)&&good(C,z)&&t<3*Math.floor(T/3)&&t%3!==2?(((x*B+y)*C+z)*T+Math.floor(t/3)):-1;
 const seen=new Set();
 for(let x=0;x<A;x++)for(let y=0;y<B;y++)for(let z=0;z<C;z++)for(let t=0;t<T;t++){
   const p=pair(x,y,z,t);if(p<0)continue;
   seen.add(p);
   for(const k of [pair(x,cyc(y+1,B),z,t),pair(x,y,cyc(z+1,C),t),pair(x,y,z,cyc(t+1,T))])
     check(k<0||k===p,"cross-pair plaquette");
 }
 check(seen.size===A*Math.floor(B/2)*Math.floor(C/2)*Math.floor(T/3),"packing count");
}
const C=(n,k)=>{if(k<0||k>n)return 0n;let c=1n;for(let i=0;i<k;i++)c=c*BigInt(n-i)/BigInt(i+1);return c;};
for(let K=2;K<=30;K++)for(let q=1;q<=K;q++)for(let s=1;s<=K;s++){
 const k=BigInt(K), b=BigInt(q), a=BigInt(s), Z=C(K,q);
 let G=0n, Q=0n;
 for(let x=0;x<=q;x++){let y=BigInt(x),w=C(s,x)*C(K-s,q-x);G+=w*(2n*b*y-y*y);Q+=w;}
 check(Q===Z,"hypergeometric");
 check(G*k>=(2n*b-1n)*b*Z,"PSD min");
 check(s!==1||G*k===(2n*b-1n)*b*Z,"sharp min");
 check(G*k*k*(k-1n)===Z*((2n*a*k-a*a)*b*b*(k-1n)-a*(k-a)*(k-b)*b),"hypergeom variance");
}
// A genuinely signed nonsplit raw polynomial on nonuniform pair blocks.
const K=4,pop=(x)=>x.toString(2).replaceAll("0","").length,u=[1,2,2,1];
const mark=(x,m)=>{let v=1n;for(let i=0;i<K;i++)if(m&(1<<i))v*=BigInt(3*((x>>i)&1)-u[i]);return v;};
const c=[-1n,3n,-2n,2n,1n,-3n,4n,1n,-4n,2n,3n,1n,-2n,1n,-2n,3n];
let min=0n,max=0n;
for(let q=1;q<=K;q++){
 const b=BigInt(q),den=3n**BigInt(K), J=Array.from({length:1<<K},(_,i)=>i).filter(i=>pop(i)===q);
 let vf=0n, vh=0n, mu=0n,muh=0n;
 for(let x=0;x<1<<K;x++){
  let w=1n;for(let i=0;i<K;i++)w*=BigInt((x>>i)&1?u[i]:3-u[i]);
  let f=c.reduce((lhs,a,m)=>lhs+a*mark(x,m),0n);if(f<min)min=f;if(f>max)max=f;
  vf+=(f-c[0])**2n*w;mu+=f*w;
  for(const j of J){
   let fhatNum=c.reduce((lhs,a,m)=>lhs+a*mark(x,m)*BigInt(q-pop(j&m)),0n);
   vh+=(fhatNum-b*c[0])**2n*w;muh+=fhatNum*w;
  }
 }
 const z=BigInt(J.length),gain=vf*b*b*z-vh;
 let expected=0n;
 for(let s=1;s<1<<K;s++){
  let ms=c[s]**2n;for(let i=0;i<K;i++)if((s>>i)&1)ms*=BigInt(u[i]*(3-u[i]));
  let gs=0n;for(const j of J){const y=BigInt(pop(j&s));gs+=2n*b*y-y*y;}
  expected+=den*ms*gs;
 }
 check(mu===c[0]*den&&muh===b*z*mu,"unbiased");
 check(gain===expected,"actual signed fixture variance");
}
check(min<0n&&max>0n,"sign changing fixture");
console.log(nchecks+" exact packing and variance checks");