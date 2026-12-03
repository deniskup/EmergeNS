// 
//  NEP.h
//  EmergeNS - App
//
//  Created by Thomas Kosc on 13/06/2025.
//  kosc.thomas@gmail.com
// adapted from https://github.com/praful12/Descender-for-CRN-escapes/tree/main
//

/*
- update read me for compilation with gsl, indicate that user should add lib and header paths to projucer file
- better handling of verbose
- calculate distance from hamilton equation of motion
- smooth start when there exists some vortex arounf fixed points
- regarding non linear solving, IPOPT to try if wish to stick to saddle point optimisation
*/

#pragma once

#include "JuceHeader.h"
//#include <nlopt.hpp>
#include <random>
#include "NEPWorker.h"
#include "NEPHelper.h"
#include "KineticLaw.h"

using namespace std;


// some typedef for readability
typedef juce::Array<double> StateVec;
typedef juce::Array<double> PhaseSpaceVec;
//typedef juce::Array<juce::Array<double>> Matrix;

// represent a curve in the concentration space
typedef juce::Array<StateVec> Curve;
// represent a curve in the momentum space
typedef juce::Array<StateVec> pCurve;
// represent a trajectory in the {concentration; momentum} space
typedef juce::Array<PhaseSpaceVec> Trajectory;



class NEP;



class NEP : public ControllableContainer, public juce::Thread/*, public Simulation::AsyncSimListener, public ContainerAsyncListener*/

{
public:
  juce_DeclareSingleton(NEP, true);
  NEP();

  NEP(juce::var data); // import from JSON
  ~NEP();
  
  Simulation * simul;
  
  enum NEPState
  {
    Descending,
    Idle
  };
  
  const char* toString(NEPState s)
  {
    switch (s)
    {
      case Descending: return "Descending";
      case Idle:       return "Idle";
      default:         return "Unknown";
    }
  }
  
  NEPState state = Idle;
  
  // adjustable parameters
  Trigger * startDescent;
  Trigger * stopDescent;
  Trigger * start_heteroclinic_study;
  Trigger * test;
  bool heteroclinic_study = false;
  BoolParameter * useGradientDescentAscent;
  EnumParameter* sst_stable;
  EnumParameter* sst_stable2;
  EnumParameter* sst_saddle;
  IntParameter * Niterations;
  IntParameter * nPointsUI;
  //IntParameter * nPoints_max;
  BoolParameter * useChangeOfVariable;
  FloatParameter * dtau;
  FloatParameter * alpha;
  FloatParameter * cutoffFreq;
  FloatParameter * maxcutoffFreq;
  StringParameter * action_threshold ;
  StringParameter * stepDescentThreshold ;
  StringParameter * toleranceUI;
  FloatParameter * stepDescentInitVal;
  //FloatParameter * timescale_factor;
  BoolParameter * maxPrinting;
  BoolParameter * adaptiveStepDescent;
  EnumParameter* initialConditions;
  EnumParameter* solverType;
  StringParameter * customInitialConditionFile;
  BoolParameter * GDAdetectConvergence;
  IntParameter * GDAcheckpoints;


  // update steady state list when updateParams is calle din Simulation
  void updateSteadyStateList();
  
  
  // methods called when container is modified
  void onContainerParameterChanged(Parameter* p) override;
  void onContainerTriggerTriggered(Trigger* t) override;
  void onChildContainerRemoved(ControllableContainer*) override;
  
  void buildReactionNetworkSnapshot();
  void reset();
  void stop();
  void run() override; // thread function

  void setCustomOutputFilename(std::string filename)
  {
    customOutputFilename = filename;
    useCustomOutputFilename = true;
  }

  
  
  
  //var getJSONData() override;

  void loadJSONData(juce::var data, bool createIfNotThere = false) override;
  
    
  // ASYNC
  class NEPEvent
  {
  public:
    enum Type
    {
      WILL_START,
      NEWSTEP,
      NOISY,
      FINISHED,
      ERROR
    };

    NEPEvent(Type _t, NEP* _nep, int _curStep = 0, double _action = 0., juce::Array<double> _H = {})
      : type(_t), nep(_nep), curStep(_curStep), action(_action), H(_H)
    {
    }

    Type type;
    NEP* nep;
    int curStep;
    double action;
    juce::Array<double> H;
  };
  
  QueuedNotifier<NEPEvent> nepNotifier;
  std::set<void*> debugKnownListeners;
  typedef QueuedNotifier<NEPEvent>::Listener AsyncNEPListener;

  void addAsyncNEPListener(AsyncNEPListener* newListener) {nepNotifier.addListener(newListener); }
  void addAsyncCoalescedNEPListener(AsyncNEPListener* newListener) { nepNotifier.addAsyncCoalescedListener(newListener);}
  void removeAsyncNEPListener(AsyncNEPListener* listener) {nepNotifier.removeListener(listener);}


  bool useNoiseForStraightLineIC = true;

  int gdaWindowSize = 50;
  int gdaMaxFlips = 5;

  
private:
    
  void setTimeNormalizationFactor(double);

  void autoSetTimeNormalizationFactor();

  Curve deterministicInitialTrajectory(StateVec&, StateVec&, int);

  Curve straightLineInitialTrajectory(StateVec&, StateVec&);

  Curve guessInitialTrajectory(StateVec&, StateVec&, int, int);

  std::pair<Curve, Curve> customInitialTrajectory(StateVec&, StateVec&);

  void initConcentrationCurve(int, int, bool useGradientDescentAscent = false);
  
  void writeDescentToFile();
  
  void filterConcentrationTrajectory();
  
  void updateDescentParams();
  
  bool descentShouldUpdateParams(double);
  
  bool descentShouldContinue(int);
  
  LiftResults nonLinearEquationSolving(const Curve&, int nls, bool, const int);
  
  LiftResults liftCurveWithGSL(const Curve&, bool, const int);
  
  void updateOptimalConcentrationCurve_old(const juce::Array<StateVec> popt, const juce::Array<double> deltaTopt);
  
  //void updateOptimalConcentrationCurve(Curve &, double);
  bool updateOptimalConcentrationCurve(Curve &, double);

  //double calculateAction(const Curve& qc, const Curve& pc, const juce::Array<double>& t);
  //juce::Array<double> calculateAction(const Curve& qc, const Curve& pc, const juce::Array<double>& t);
  
  double backTrackingMethodForStepSize(const Curve& c, LiftResults&);
  
  //filtering
  void applyButterworthFilter(juce::Array<double>&, std::vector<juce::dsp::IIR::Filter<double>>&);

  void resampleInSpaceUniform(juce::Array<StateVec>& signal, int); 
  void resampleInSpaceUniform(juce::Array<StateVec>& signal, int, juce::Array<StateVec>* jointSignal); // overload

  void resampleInTimeUniform(juce::Array<StateVec>& signal, int);
  //void lowPassFiltering(Array<StateVec>&, bool);
  
  //void nextStepHamiltonEoM(StateVec& q, StateVec& p, double dt, const bool forward, bool & shouldStop, Trajectory&);
  
  pair<Trajectory, Trajectory>  integrateHamiltonEquations(StateVec, StateVec);

  void hamiltonEoMVerification();
  
  void heteroclinicStudy();

  void gradientDescentAscent();

  bool GDAcheckCurveValidity(const Curve& qcurve, const Curve& pcurve);

  void GDAresetCurves();

  bool GDAhasConverged();

  bool GDAoscillates();

  void GDAerror(bool&);

  void gdaFinish(const double&, const double&);

  void GDAwriteDescentToFile();
  
  void GDAsaveLastIterationToFile();
  
  void debuggingFunction();
  
  // snapshot of the reaction network
  CRNSnapshot crn;
  
  KineticLaw * kinetics; // to calculate kinetics
  
  // NEP worker jobs
  //juce::ThreadPool pool;
  
  // NEP solver for calculations
  NEPSolver * nepsolver;
  
  // global variable describing the state of the descent
  Curve g_qcurve;
  pCurve g_pcurve;
  Curve g_ucurve;
  Curve g_vcurve;

  
  pCurve g_smooth_pcurve;
  double length_qcurve = 0.;
  juce::Array<double> g_times;
  double action;
  double action_stat;
  double metric = 1.; // distance from hamilton's equation of motion
  juce::Array<StateVec> dAdq, dAdq_filt;

  // number of sampling points
  int nPoints;
  int nPoints_increment = 10;
  bool justUpdatedSampling = false;

  // descent step
  int gdaNsteps = 0;
  
  // decides whether concentration curve cab be update q^{i+1} = q^{i} - dA/dq
  bool canUpdateConcentrationCurve = true;
  
  // sample rate, calculated from current qcurve
  double sampleRate;
  
  // #para
  double stepDescent;
  double stepDescentInit_dynamic;
  double tolerance = 1e-5;
  //double tolerance_mu_init = 1e-5;
  //double tolerance_mu_min = 1e-10;
  //double tolerance_mu;
  double d_action_threshold = 1e-5;
  double d_stepDescentThreshold = 1e-5;

  double ds, dx;
  
  // normalization parameters
  //double timescale_factor = 1.;


 


  bool useCustomOutputFilename = false;
  std::string customOutputFilename;


  // for printing history to file
  //Array<double> actionDescent;
  juce::Array<int> iterationDescent;
  juce::Array<juce::Array<double>> actionDescent;
  juce::Array<juce::Array<double>> actionDescent_stat;
  juce::Array<juce::Array<double>> timeDescent;
  juce::Array<Trajectory> trajDescent; // keep track of descent history in (q ; p) space
  juce::Array<Trajectory> smooth_pcurve_Descent; 
  juce::Array<Trajectory> dAdqDescent; // keep track of gradient history
  juce::Array<Trajectory> dAdqDescent_filt; // keep track of filtered gradient history
  juce::Array<Trajectory> dAdqDescent_dHdq; 
  juce::Array<Trajectory> dAdqDescent_dpdt; 
  juce::Array<juce::Array<int>> gslStatus_descent;
  juce::Array<juce::Array<int>> collinearityStatus_descent;
  juce::Array<juce::Array<double>> residuals_H_descent;
  juce::Array<Trajectory> residuals_p_descent;
    
  ofstream debugfile;

  

   
};

