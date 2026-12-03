const U=10n**80n;
const decimal=s=>{let [a,b='']=s.split('.');return BigInt(a+b.padEnd(80,'0'));};
const qpow=(a,b)=>(a*b+U-1n)/U;
const eps=decimal("0.00000000001");
const qadd=(x,y)=>[x[0]+y[0],x[1]+y[1]+qpow(eps,x[0]+y[0])];
const qmul=(...args)=>args.reduce((x,y)=>[qpow(x[0],y[0]),qpow(x[1],y[0]+y[1])+qpow(x[0],y[1])+qpow(eps,qpow(x[0],y[0]))]);
const J=(s,e)=>[decimal(s),decimal(e)], 
 g=J("0.0000041","0.000000000000005"),
 c=J("0.00000285","0.000000000000005"),
 s=J("0.00000168","0.000000000000005"),
 l=J("0.10","0.0000000001"),
 x=J("2.15","0.000000002"),
 y=J("2.75","0.000000002");
const u=qadd(c,qmul(g,x,l)),v=qadd(c,qmul(l,y,g)),
 m=qadd(qadd(s,qmul(c,x,l)),qmul(l,y,u)),
 tr=qmul(y,g,x,g), ms=qmul(v,x,g,y,u);
const F=qadd(ms,qmul([4n*tr[0],24n*tr[1]+qpow(eps,24n*tr[0])],m));
const ep=decimal("0.00000002");
const round=qpow(decimal("0.25"),F[1]+qpow(F[0]+F[1],2n*ep+qpow(ep,ep)+decimal("0.00000000002")));
if(round>=decimal("0.000000000000000000000028"))throw Error('bound');
console.log(Number(round)/Number(U));
