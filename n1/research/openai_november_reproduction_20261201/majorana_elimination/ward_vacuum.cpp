// Share the interval primitives and node format of the original, hash-pinned replay.
#define main first_ward_integral_main
#include "ward_integral.cpp"
#undef main

// Positive-real nodes only. Convergence of the angular extension is proved separately.
I log_pi_radius(I angular_square) {
    I x=pi*root(angular_square)/4;
    I u=(x-I(1))/(x+I(1)), u2=square(u), term=u, sum=term;
    if (std::max(-u.lo,u.hi)>=.25) throw std::runtime_error("angular logarithm range");
    for(int k=1;k<=15;++k) {
        term=term*u2;
        sum=sum+term/I(2*k+1);
    }
    // 2*(1/4)^33/(1-1/16) < 2^-64.
    const I log4{0x1.62e42fefa39efp+0,0x1.62e42fefa39f0p+0};
    return log4+I(2)*sum+I(-0x1p-64,0x1p-64);
}

Moments unweighted(I t,const std::array<I,3>& space,int cutoff) {
    std::array<std::vector<I>,3> squared;
    for(int j=0;j<3;++j)
        for(int n=-cutoff;n<=cutoff;++n) squared[j].push_back(square(space[j]+I(2*n)*pi));
    I cosine=even_series(square(t),0,true), density=1, sum=0;
    for(int i=0;i<=2*cutoff;++i) for(int j=0;j<=2*cutoff;++j) {
        I plane=squared[0][i]+squared[1][j];
        for(int k=0;k<=2*cutoff;++k) {
            if(i==cutoff && j==cutoff && k==cutoff) continue;
            I q=root(plane+squared[2][k]), z=third_winding(q), z2=square(z);
            I e=z*z2, e2=square(e), shift=I(2)*e*cosine;
            I plus=I(1)+e2+shift, minus=I(1)+e2-shift;
            density=density*square(plus/minus);
            sum=sum+I(2)*q*(z2+square(z2))*(I(1)-e2)/(plus*minus);
        }
    }
    return {density,sum};
}

struct Pair {I vacuum,marked;};

Pair sector(I s,const std::array<I,4>& v,I angular_square,int time,int cutoff,I central,Bound tail) {
    I t=s*v[time], q2=0;
    std::array<I,3> space;
    int n=0;
    for(int j=0;j<4;++j) if(j!=time) {
        space[n++]=s*v[j];
        q2=q2+square(s*v[j]);
    }
    Moments other=unweighted(t,space,cutoff);
    I radial=q2*square(even_series(q2/4,1,false))/2;
    I minus=radial+square(t)*square(even_series(square(t)/4,1,true))/2;
    I plus=radial+I(2)*square(even_series(square(t)/4,0,true)), h=plus/minus;
    I cleared=I(2)*q2*even_series(q2/9,0,false)*even_series(q2,1,false)*h/square(minus);
    I common=other.density*tail.density_factor/central;
    I vacuum=common*square(h);
    I marked=(vacuum+I(2)/norm*common*(square(h)*(other.bracket+tail.bracket_tail)+cleared))/3;
    I pole=I(1)/(square(square(s))*square(angular_square));
    I jacobian=I(32)/pi*square(s)*s;
    I cap=I(32)/square(pi)*log_pi_radius(angular_square)/square(angular_square);
    return {jacobian*(vacuum-pole)+cap,jacobian*(marked-pole)+cap};
}

int main(int argc,char** argv) {
    if(argc!=6) return 2;
    int order=std::stoi(argv[2]), cutoff=std::stoi(argv[3]);
    int shard=std::stoi(argv[4]), parts=std::stoi(argv[5]);
    if(order<2 || cutoff<5 || cutoff>16 || parts<=0 || shard<0 || shard>=parts) return 2;
    if(std::fegetround()!=FE_TONEAREST) return 3;
    init_table();
    std::ifstream input(argv[1]);
    std::vector<Node> nodes;
    std::string a,b,c,d;
    while(input>>a>>b>>c>>d) nodes.push_back({{std::stod(a),std::stod(b)},{std::stod(c),std::stod(d)}});
    if(static_cast<int>(nodes.size())!=order) return 2;
    Bound tail=omitted(cutoff);
    // R <= 5*q*exp(-2*q/3); on omitted shells (2k-1)*pi<=q<12k.
    I k=cutoff+1, ratio=(k+I(1))/k;
    I remainder=I(26*5*12*9)*powi(k,3)/powi(50,cutoff+1)/(I(1)-powi(ratio,3)/50);
    tail.bracket_tail={0,remainder.hi};
    I central=I(16)*unweighted(0,{0,0,0},cutoff).density*tail.density_factor;
    Pair total{};
    long long count=0;
    for(int r=shard;r<order;r+=parts) for(int i=0;i<order;++i)
        for(int j=i;j<order;++j) for(int k=j;k<order;++k) {
            I s=pi*nodes[r].point;
            std::array<I,4> v{1,nodes[i].point,nodes[j].point,nodes[k].point};
            I angular_square=I(1)+square(v[1])+square(v[2])+square(v[3]);
            int permutations=i==k?1:(i==j || j==k?3:6);
            I weight=I(permutations)*nodes[r].price*nodes[i].price*nodes[j].price*nodes[k].price;
            Pair local{};
            for(int time=0;time<4;++time) {
                auto value=sector(s,v,angular_square,time,cutoff,central,tail);
                local.vacuum=local.vacuum+value.vacuum;
                local.marked=local.marked+value.marked;
            }
            total.vacuum=total.vacuum+weight*local.vacuum;
            total.marked=total.marked+weight*local.marked;
            count+=4;
        }
    for(auto x:{total.vacuum,total.marked})
        if(!std::isfinite(x.lo) || !std::isfinite(x.hi) || x.lo>x.hi) return 3;
    std::cout<<shard<<" "<<parts<<" "<<count<<std::hexfloat<<" "<<total.vacuum.lo<<" "<<total.vacuum.hi
             <<" "<<total.marked.lo<<" "<<total.marked.hi<<std::endl;
}
