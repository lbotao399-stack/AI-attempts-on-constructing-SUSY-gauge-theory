// Exact rational points on unit circle test the *native normalization* Ward identity.
let count=0;const ck=x=>{if(!x)throw Error('check '+count);count++};
for(let p=-20n;p<=20n;p++)for(let q=1n;q<=12n;q++)for(let k=1n;k<=5n;k++){
 const mDen=7n, mNum=k, d=p*p+q*q,c=q*q-p*p,s=2n*p*q;
 const D=2n*mDen*d,A=(mDen+mNum)*d+(mDen-mNum)*c,B=(mDen-mNum)*s,E=A*A+B*B;
 ck(D>0n&&E>0n);
 // m*(D^2/E)=(1+m)*(A D/E)-1.
 ck(mNum*D*D===(mDen+mNum)*A*D-mDen*E);
 // Exact source-density derivative: d/dm log(squared norm)
 // equals 2*(Re inverse-1)/(1-m).
 const dA=d-c,dB=-s;
 ck((mDen-mNum)*(A*dA+B*dB)===A*D-E);
}
if(typeof console!=="undefined")console.log(count+' exact identities');count
