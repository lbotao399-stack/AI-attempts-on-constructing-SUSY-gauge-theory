const f=(a,b=1)=>[BigInt(a),BigInt(b)], A=([a,b],[c,d])=>[a*d+b*c,b*d], N=([a,b])=>[-a,b], S=(a,b)=>A(a,N(b)), M=([a,b],[c,d])=>[a*c,b*d], D=([a,b],[c,d])=>c<0n?[-a*d,-b*c]:[a*d,b*c], C=([a,b],[c,d])=>a*d-b*c, sq=a=>M(a,a);
const one=f(1),zero=f(0),two=f(2),four=f(4);
let cnt=0,cert=0,seed=51;
const rnd=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>12);
for(let i=0;i<12000;i++){
 const a=1+rnd()%40,b=1+rnd()%40,n=1+rnd()%7,m=n+rnd()%10;
 const ww=f(n,m),d0=f(a*a+b*b),x=D(M(ww,f(a*a)),d0),y=D(M(ww,f(b*b)),d0);
 const u=f(2*a*b,a*a+b*b), h=D(M(two,M(x,y)),A(x,y));
 const jl=1+rnd()%40,jr=jl+1+rnd()%(50-jl); const l=f(jl,60),r=f(jr,60);
 const lam=D(one,A(l,r)),d=D(M(l,r),M(two,A(l,r))), z=M(h,S(D(one,u),lam)), zPoly=D(S(u,M(lam,sq(u))),two);
 const mx=S(D(one,l),lam), band=C(u,l)>=0n&&C(u,r)<=0n;
 if(C(h,D(M(ww,sq(u)),two))!==0n)throw Error('h');
 if((!band&&C(z,d)>0n)||(C(z,zero)>=0n&&C(z,zPoly)>0n))throw Error('outside envelope');
 const pair=M(h,D(A(x,y),two));const lhs=band?pair:zero;const rhs=M(D(M(four,d),sq(mx)),S(z,d));
 if(C(lhs,rhs)<0n)throw Error('actual AP band');
 if(C(z,d)>0n)cert++;cnt+=3;
}
if(!cert)throw Error('no positive witnesses');
console.log(cnt+' exact rational annulus inequalities; '+cert+' positive witnesses');

let mp=0,mpPositive=0;
for(let i=0;i<6000;i++){
 const low=f(rnd()%14,7), high=A(low,f(1+rnd()%14,7));
 const states=Array.from({length:5},()=>f(11+rnd()%20,11+rnd()%20));
 const norms=states.map(()=>f(rnd()%15,2));
 const cosh=x=>D(A(x,D(one,x)),two), cosh2=x=>cosh(sq(x));
 const sum=a=>a.reduce((r,x)=>A(r,x),zero);
 const moments=[sum(norms),sum(norms.map((x,j)=>M(x,cosh(states[j])))),sum(norms.map((x,j)=>M(x,cosh2(states[j]))))];
 const m1=S(moments[1],moments[0]),m2=D(A(S(moments[2],M(f(4),moments[1])),M(f(3),moments[0])),two);
 const pts=states.map(x=>S(cosh(x),one));
 const W=S(S(M(A(low,high),m1),m2),M(M(low,high),moments[0]));
 const W2=sum(pts.map((x,j)=>M(norms[j],M(S(x,low),S(high,x)))));
 const mass=sum(norms.filter((x,j)=>C(pts[j],low)>=0n&&C(pts[j],high)<=0n));
 if(C(W,W2)!==0n||C(M(mass,sq(S(high,low))),M(four,W))<0n)throw Error("same circumference separated annulus");
 if(C(W,zero)>0n)mpPositive++;mp+=2;
}
if(!mpPositive)throw Error("no positive three-clock witness");
console.log(mp+' exact same-circumference annulus comparisons; '+mpPositive+' positive witnesses');
